import Kpz.ThermalRegister.CanonicalAdjoint
import Kpz.ThermalCurrent.VertexPowerFrame

/-!
# A common direction for a weight

A weight gives a linear combination of Cartan generators. The trace
pairing recovers its coordinates in the compact Lie algebra, so that
the same element can act on all representations.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalCurrent Kpz.CurrentBound
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister.Casimir

variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin n)} {S : Setting N d}
variable {L J : Type} [Fintype L] [Fintype J] {R : RootBasis V L J}
  {ρ ω η : L → ℝ} {x : Fin N → ℝ} {s : ℝ} {X : Matrix (Fin n) Unit ℂ}

/-- Lie algebra coordinates with respect to the orthonormal compact basis. -/
def coords (V : Rep G (Fin n)) : One n →ₗ[ℂ] (Fin N → ℂ) :=
  (V.cT : ℂ)⁻¹ • Covariant.coeff V

lemma coords_lc (hV : V.cT ≠ 0) (v : Fin N → ℂ) :
    coords V (V.lc v) = v := by
  rw [coords,LinearMap.smul_apply,Covariant.coeff_lc,
    inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hV)]

lemma lc_coords (hV : V.cT ≠ 0) {M : One n} (hm : M ∈ lieImage V) :
    V.lc (coords V M) = M := by
  obtain ⟨v,rfl⟩ := hm
  rw [coords_lc hV]

lemma linearH_mem (R : RootBasis V L J) (ω : L → ℝ) :
    R.linearH ω ∈ lieImage V :=
  (lieImage V).sum_mem fun a _ => (lieImage V).smul_mem _ (R.cartan a)

lemma linearH_star (R : RootBasis V L J) (ω : L → ℝ) :
    (R.linearH ω)ᴴ = R.linearH ω := by
  simp only [RootBasis.linearH,conjTranspose_sum,conjTranspose_smul,
    Complex.star_def,Complex.conj_ofReal,R.herm]

def direction (R : RootBasis V L J) (ω : L → ℝ) : Fin N → ℝ :=
  fun b => (coords V (R.linearH ω) b).re

theorem direction_act (R : RootBasis V L J) (hV : V.cT ≠ 0) (ω : L → ℝ) :
    V.act (direction R ω) = R.linearH ω := by
  have he := lc_coords hV (linearH_mem R ω)
  exact (V.lc_eq_act_of_herm hV (by rw [he,linearH_star])).symm.trans he

lemma coords_linearH (hV : V.cT ≠ 0) (hx : V.act x = R.linearH ω) :
    coords V (R.linearH ω) = fun a => (x a:ℂ) := by
  rw [← hx,V.act_eq_lc,coords_lc hV]

lemma ad_coords (hV : V.cT ≠ 0) {M : One n} (hm : M ∈ lieImage V)
    (x : Fin N → ℝ) : adH G x *ᵥ coords V M = coords V (adM (V.act x) M) := by
  apply V.lc_injective hV
  rw [← V.comm_act_lc,lc_coords hV hm,lc_coords hV (lieImage_ad (by
    rw [V.act_eq_lc]; exact LinearMap.mem_range_self _ _) hm),ad_apply]

lemma linearH_lower (R : RootBasis V L J) (ω : L → ℝ) (j : J) :
    adM (R.linearH ω) (R.F j) = -(R.values ω j:ℂ) • R.F j := by
  have he := congrArg Matrix.conjTranspose (R.linearH_eig ω j)
  rw [ad_apply,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,linearH_star,
    conjTranspose_smul,Complex.star_def,Complex.conj_ofReal] at he
  rw [RootBrackets.F,ad_apply,neg_smul,← he,neg_sub]

lemma linearH_cartan (R : RootBasis V L J) (ω : L → ℝ) (a : L) :
    adM (R.linearH ω) (R.H a) = 0 := by
  simp only [RootBasis.linearH,ad_sum_left,ad_smul_left,R.abelian,
    smul_zero,Finset.sum_const_zero]

end Kpz.ThermalRegister.Casimir
