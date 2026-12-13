import Kpz.Profile.ScatterGaugeMixing
import Kpz.Profile.ScatterGaugeMultiplier

/-!
# A momentum estimate for signed collections of scales

The variance bound applies simultaneously at almost every momentum,
with no restriction near the origin. Both the number of rows in a
scale and their representation dimensions may vary. The target is
the deterministic translation chord.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum Kpz.LaxFamily
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut.Contact
open Scatter RectangleModule Optical Innovation Real

variable {n d m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
  {α : Type} [Fintype α] {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}
  {D B ρ : ℝ} {x : Fin m → α → Mark d} {c : Fin m → α → ℝ}

namespace Scales

def combined (x : Fin m → α → Mark d) (c : Fin m → α → ℝ) (q : Matrix (Fin d) (Fin d) ℂ) :=
  ∑ i, ∑ j, (c i j:ℂ) • markVector hS (x i j) q

theorem combined_norm (h : Scales x c D B ρ) (k : Fin n) :
    ‖combined hS x c (normalizedProbe (S.V.T k))‖^2 ≤
      m*B^2*(D+6*m*ρ)*n := by
  have hχ := (basis_charge S k).1
  have hv := S.cV_pos
  have he : combined hS x c (normalizedProbe (S.V.T k)) =
      (Real.sqrt S.V.cT:ℂ)⁻¹ • (∑ i, piece hS x c i k) := by
    simp only [combined,piece,linear,colourVector,markVector_normalized,hχ,Finset.smul_sum,
      smul_comm _ ((Real.sqrt S.V.cT:ℂ)⁻¹)]
  rw [he,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,inv_pow,Real.sq_sqrt hv.le,inv_mul_le_iff₀ hv]
  exact (h.total hS k).trans_eq (by ring)

variable {hS} {q Q : Matrix (Fin d) (Fin d) ℂ} (J : JointRows hS q Q κ)

def totalDeviation (x : Fin m → α → Mark d) (c : Fin m → α → ℝ) (p : ℝ × Ω) :=
  ∑ i, ∑ j, (c i j:ℂ) * deviation J (x i j) p

lemma total_balance (x : Fin m → α → Mark d) (c : Fin m → α → ℝ) :
    ∀ᵐ p ∂brillouin ⊗ₘ κ, totalDeviation J x c p =
      (1-Abel.phase p.1)*J.spectrum.coefficient (combined hS x c Q) p := by
  have he (i : Fin m) := linear_balance
    (f := fun j => deviation J (x i j)) (X := fun j => markVector hS (x i j) Q)
    (fun j => (c i j:ℂ)) (fun j => (mark_balance J _).2)
  have h := linear_balance (D := J.spectrum)
    (X := fun i => ∑ j, (c i j:ℂ) • markVector hS (x i j) Q)
    (f := fun i p => ∑ j, (c i j:ℂ)*deviation J (x i j) p) (fun _ => 1) he
  simpa only [one_mul,one_smul,totalDeviation,combined] using h

lemma combined_mem (x : Fin m → α → Mark d) (c : Fin m → α → ℝ) :
    combined hS x c Q ∈ J.spectrum.space :=
  Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ =>
    Submodule.smul_mem _ _ (mark_balance J _).1

lemma combined_anchored (x : Fin m → α → Mark d) (c : Fin m → α → ℝ)
    (hh : Qᴴ = Q) (ht : trace Q = 0) :
    combined hS x c Q ∈ Kf d :=
  Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ =>
    Submodule.smul_mem _ _ (markVector_anchored hS _ hh ht)

variable [IsMarkovKernel κ]

theorem spectral (h : Scales x c D B ρ) (k : Fin n)
    (A : JointRows hS (S.V.T k) (normalizedProbe (S.V.T k)) κ) :
    ∀ᵐ p ∂brillouin, (∫ z, ‖totalDeviation A x c (p,z)‖^2 ∂κ p) ≤
      4*π*(m*B^2*(D+6*m*ρ)*n)*Dk p^2 := by
  have hx := combined_mem A x c
  have hy := combined_anchored (hS := hS) x c A.hermitian A.traceless
  filter_upwards [balance_variance hx hy (total_balance A x c)] with p hp
  exact hp.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.combined_norm hS k) (by positivity)) (sq_nonneg _))

end Scales
end Kpz.Profile.Cut.Contact
