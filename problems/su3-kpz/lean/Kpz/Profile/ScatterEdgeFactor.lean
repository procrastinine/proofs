import Kpz.Profile.ScatterPositiveTransport
import Kpz.Profile.ScatterSpectralAction

/-!
# The off-diagonal coefficient in the unitary gate

Taking the positive square root of the exchange replaces (Z + t)Y
by gₜ(Z)Y. The odd scalar function gₜ extends to t = 1 and vanishes
on the two smallest contents there.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix
open scoped ComplexOrder MatrixOrder

namespace Kpz.Profile.Scatter

def edgeFactor (t z : ℝ) := z * Real.sqrt (1 - t^2 / z^2)

lemma edge_odd (t z : ℝ) : edgeFactor t (-z) = -edgeFactor t z := by
  rw [edgeFactor, edgeFactor, neg_sq, neg_mul]

lemma edge_square {z t : ℝ} (hz : 1 ≤ |z|) (ht : |t| ≤ 1) :
    edgeFactor t z ^ 2 = z^2 - t^2 := by
  have hn : 0 < z^2 := by nlinarith [sq_abs z]
  have he : t^2 ≤ z^2 := sq_le_sq.mpr (ht.trans hz)
  rw [edgeFactor, mul_pow, Real.sq_sqrt (sub_nonneg.mpr ((div_le_one hn).mpr he)),
    mul_sub, mul_one, mul_div_cancel₀ _ hn.ne']

lemma edge_transport {z t μ : ℝ} (ht : |t| < 1) (hz : 1 ≤ |z|) (hμ : 0 < μ) :
    (-z + t) * Real.sqrt ((z + t) / (z - t) * μ) =
      Real.sqrt μ * edgeFactor t (-z) := by
  have hr := relative_ratio ht hz
  have ht' := abs_lt.mp ht
  have hn : z ≠ 0 := abs_pos.mp (by linarith)
  have hp : 0 < (z - t) / z := by
    rcases le_abs.mp hz with h | h
    · exact div_pos (by linarith) (by linarith)
    exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  have he : 1 - t^2 / z^2 = ((z-t)/z)^2 * ((z+t)/(z-t)) := by
    have := hr.1
    field_simp
    ring
  rw [edge_odd, edgeFactor, he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp.le,
    Real.sqrt_mul hr.2.le]
  field_simp
  ring

variable {ι : Type} [Fintype ι] [DecidableEq ι] {V Z Y : Matrix ι ι ℂ} {t : ℝ}

lemma RelativeTransport.sqrt_relation (h : RelativeTransport V Z Y t)
    (hc : Commute V Z) (ha : Z * Y = -(Y * Z)) (hZ : Z.IsHermitian)
    (ht : |t| < 1) (hg : AwayFromZero Z) (hV : V.PosDef) :
    CFC.sqrt V * ((Z + (t : ℂ) • 1) * Y) =
      (cfc (edgeFactor t) Z * Y) * CFC.sqrt V := by
  apply common_ext hV.1 hZ hc
  intro v hv₀ μ z hv hz
  have hs := hg v hv₀ z hz
  have hμ := positive_eigenvalue hV hv₀ hv
  have hf : Z *ᵥ Y *ᵥ v = ((-z : ℝ) : ℂ) • Y *ᵥ v := by
    rw [Complex.ofReal_neg, anticommuting_flip ha hz]
  rw [← mulVec_mulVec, ← mulVec_mulVec, add_mulVec, smul_mulVec, one_mulVec, hf,
    ← add_smul, mulVec_smul, sqrt_on_vector hV (h.eigenvalue ha ht hs hv hz), smul_smul,
    ← mulVec_mulVec, sqrt_on_vector hV hv, mulVec_smul, ← mulVec_mulVec,
    cfc_on_vector hZ _ hf, smul_smul]
  congr 1
  rw [← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_mul, edge_transport ht hs hμ]

lemma edge_anticommutation (ha : Z * Y = -(Y * Z)) (hZ : Z.IsHermitian) (t : ℝ) :
    cfc (edgeFactor t) Z * Y = -(Y * cfc (edgeFactor t) Z) := by
  apply Matrix.ext_of_mulVec_single
  intro i
  refine hermitian_test (W := LinearMap.eqLocus (cfc (edgeFactor t) Z * Y).mulVecLin
    (-(Y * cfc (edgeFactor t) Z)).mulVecLin) hZ ?_ (Pi.single i 1)
  intro v _ z hz
  have hf : Z *ᵥ Y *ᵥ v = ((-z : ℝ) : ℂ) • Y *ᵥ v := by
    rw [Complex.ofReal_neg, anticommuting_flip ha hz]
  change (cfc (edgeFactor t) Z * Y) *ᵥ v = (-(Y * cfc (edgeFactor t) Z)) *ᵥ v
  rw [neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, cfc_on_vector hZ _ hf,
    cfc_on_vector hZ _ hz, edge_odd, Complex.ofReal_neg, neg_smul, mulVec_smul]

lemma edge_square_matrix (hZ : Z.IsHermitian) (hg : AwayFromZero Z) (ht : |t| ≤ 1) :
    cfc (edgeFactor t) Z * cfc (edgeFactor t) Z = Z * Z - ((t : ℂ)^2) • 1 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  refine hermitian_test (W := LinearMap.eqLocus
    (cfc (edgeFactor t) Z * cfc (edgeFactor t) Z).mulVecLin
    (Z * Z - ((t : ℂ)^2) • 1).mulVecLin) hZ ?_ (Pi.single i 1)
  intro v hv z hz
  change (cfc (edgeFactor t) Z * cfc (edgeFactor t) Z) *ᵥ v =
    (Z * Z - ((t : ℂ)^2) • 1) *ᵥ v
  rw [← mulVec_mulVec, cfc_on_vector hZ _ hz, mulVec_smul, cfc_on_vector hZ _ hz, smul_smul,
    sub_mulVec, ← mulVec_mulVec, hz, mulVec_smul, hz, smul_smul, smul_mulVec, one_mulVec, ← sub_smul]
  congr 1
  rw [← sq, ← sq, ← Complex.ofReal_pow, edge_square (hg v hv z hz) ht]
  push_cast
  rfl

end Kpz.Profile.Scatter
