import Kpz.ThermalRegister.SpinThreshold

/-!
# Moment bounds in the two regimes

At small Casimir the second moment pays the quadratic cost of
the logarithmic test. Above that range the mean degree grows
linearly with the width and the drift is bounded away from zero.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}

namespace Casimir

variable {e : Fin (Sec.k+1) → ℝ} {R : Gate α d}
  {J : Fin N → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} {c : ℝ}

variable [NeZero d] {a W C L D J K F s y u γ : ℝ}

lemma degree_large {x : Fin N → ℝ} {r τ : ℝ} (hr : 1 ≤ r) (hω : x ⬝ᵥ x = a) (ha : 0 < a)
    (hw : 0 < W) (hs : 1 ≤ s) (hτ : 0 ≤ τ)
    (hy : 0 < N*A.cT) (hmax : r^2*(N*A.cT) ≤ W*s^2)
    (hc : τ*s^2 ≤ 128*(N*S.V.cT)*r^2*c) :
    τ*degreeRate S a W*s ≤ meanDegree A s x c := by
  have hv := site_positive S
  have hp : 0 < s := by linarith
  rw [meanDegree,hω,degreeRate,← mul_div_assoc,div_mul_eq_mul_div,← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity : 0 < 256*(N*S.V.cT)*W) (by positivity)).mpr
  have h₁ := mul_le_mul_of_nonneg_left hmax (by positivity : 0 ≤ 2*a*s*τ)
  have h₂ := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2*a*s*W)
  apply le_of_mul_le_mul_left _ (show 0 < r^2 by positivity)
  linarith only [h₁,h₂]

lemma variance_scale (w : WidthRange S a W C L D J K F s γ)
    (hc : 1 ≤ c) (hy : 0 < y) (hmax : y ≤ W*s^2) (hγ : 0 < γ) (hv : S.V.cT*(γ*c)^2 ≤ 4*y*u) :
    1*(1+c)^2 ≤ F*s^2*u := by
  have hp := S.cV_pos
  have hu : 0 ≤ u := nonneg_of_mul_nonneg_right
    ((by positivity : 0 ≤ S.V.cT*(γ*c)^2).trans hv) (by positivity : 0 < 4*y)
  have hh := mul_le_mul_of_nonneg_right hmax hu
  have ht := mul_le_mul_of_nonneg_right w.variance_scale
    (by positivity : 0 ≤ s^2*u)
  have hj := mul_le_mul_of_nonneg_left
    (show (1+c)^2 ≤ 4*c^2 by nlinarith) (show 0 ≤ S.V.cT*γ^2 by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < S.V.cT*γ^2 by positivity)
  linarith only [hv,hh,ht,hj]

lemma average_scale (w : WidthRange S a W C L D J K F s γ) (hc : 0 ≤ c)
    (hu : u*s^3 ≤ driftConstant S C L D*c) :
    u*s^3 ≤ F*1*(1+c) := by
  have ht := mul_le_mul_of_nonneg_right w.error_scale hc
  linarith only [w.positive,ht,hu]

lemma penalty_scale (w : WidthRange S a W C L D J K F s γ)
    (ha : 0 < a) (hw : 0 < W) (hj : 0 < J) (hk : 0 ≤ K) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hmax : c ≤ 4*(W*s^2)) (hy : γ^2/32*degreeRate S a W*s ≤ y)
    (hu : J*s^3*u ≤ J*driftConstant S C L D*c + γ^2*(s^2*S.V.cT*K - s*S.V.cT*y^2)) :
    F*u ≤ -1 := by
  have hs : 0 < s := zero_lt_one.trans_le w.width
  have hv := S.cV_pos
  have hγ := w.nonneg
  have h₁ := mul_le_mul_of_nonneg_right w.drift (sq_nonneg s)
  have h₂ := mul_le_mul_of_nonneg_left hmax
    (mul_nonneg hj.le (driftConstant_nonneg S hc hd L))
  have hr := degreeRate_pos S ha hw
  have h₃ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hy 2) (show 0 ≤ γ^2*(s*S.V.cT) by positivity)
  have h₀ : γ^2*(s^2*S.V.cT*K) ≤ s^2*S.V.cT*K :=
    mul_le_of_le_one_left (by positivity) (pow_le_one₀ hγ w.bounded)
  have h₄ : 2 * J*s^3*u ≤ -(s^3*(S.V.cT*(γ^3/32*degreeRate S a W)^2)) := by
    linarith only [hu,h₁,h₂,h₃,h₀]
  have h₅ := mul_le_mul_of_nonneg_left h₄ (zero_le_one.trans w.positive)
  have h₆ := mul_le_mul_of_nonneg_left w.drift_scale (by positivity : 0 ≤ s^3)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*J*s^3)
  linarith only [h₅,h₆]

end Casimir

end Kpz.ThermalRegister
