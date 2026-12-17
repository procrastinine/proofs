import Kpz.ThermalRegister.SpinPenalty

/-!
# Width thresholds for the two Casimir regimes

All thresholds depend only on the physical site, the grading data
and the fixed root lists. The scale multiplying the logarithmic
hitting time is chosen before the width or the sector.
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

open Filter

variable [NeZero d]

def degreeRate (S : Setting N d) (a W : ℝ) :=
  a / (256*(N*S.V.cT)*W)

lemma site_positive (S : Setting N d) : 0 < N*S.V.cT :=
  mul_pos (by exact_mod_cast S.N_pos) S.cV_pos

lemma degreeRate_pos (S : Setting N d) {a W : ℝ} (ha : 0 < a) (hw : 0 < W) :
    0 < degreeRate S a W := by
  have := site_positive S
  unfold degreeRate
  positivity

structure WidthRange (S : Setting N d) (a W C L D J K F s : ℝ) : Prop where
  width : 1 ≤ s
  edge : C ≤ s
  bands : 4*D ≤ s
  coefficient : (N*S.V.cT)^2 ≤ S.V.cT*(a*s^2)
  derivative : 128*(N*S.V.cT)*Real.sqrt (N*S.V.cT*W) ≤ s
  drift : 2*(4*J*driftConstant S C L D*W + S.V.cT*K) ≤
    s*(S.V.cT * degreeRate S a W^2)
  positive : 1 ≤ F
  variance_scale : 16*W ≤ F*S.V.cT
  drift_scale : 2*J ≤ F*(S.V.cT*degreeRate S a W^2)
  error_scale : driftConstant S C L D ≤ F
  size_scale : 1+4*W ≤ F
  time_scale : factor F (jumpFactor S)*F ≤ s

theorem width_range (S : Setting N d) {a W : ℝ} (ha : 0 < a) (hw : 0 < W)
    (C L D J K : ℝ) :
    ∃ F : ℝ, 1 ≤ F ∧ ∀ᶠ s : ℕ in atTop, WidthRange S a W C L D J K F s := by
  let v := S.V.cT
  let R := degreeRate S a W
  have hv : 0 < v := S.cV_pos
  have hr : 0 < R := degreeRate_pos S ha hw
  let F := max (1+4*W) (max (16*W/v) (max (2*J/(v*R^2)) (driftConstant S C L D)))
  have h₁ : 1+4*W ≤ F := le_max_left _ _
  have h₂ : 16*W/v ≤ F := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : 2*J/(v*R^2) ≤ F :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₄ : driftConstant S C L D ≤ F :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hf : 1 ≤ F := by linarith
  refine ⟨F,hf,?_⟩
  have ht (t : ℝ) : ∀ᶠ s : ℕ in atTop, t ≤ (s:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [ht 1,ht C,ht (4*D),ht ((N*v)^2/(v*a)),
    ht (128*(N*v)*Real.sqrt (N*v*W)),
    ht (2*(4*J*driftConstant S C L D*W + v*K)/(v*R^2)),
    ht (factor F (jumpFactor S)*F)] with s hs hC hD hc he hd hl
  refine ⟨hs,hC,hD,?_,he,(div_le_iff₀ (by positivity : 0 < v*R^2)).mp hd,
    hf,(div_le_iff₀ hv).mp h₂,(div_le_iff₀ (by positivity : 0 < v*R^2)).mp h₃,h₄,h₁,hl⟩
  have hm := (div_le_iff₀ (mul_pos hv ha)).mp hc
  rw [mul_comm (s:ℝ)] at hm
  rw [← mul_assoc]
  exact hm.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hs two_ne_zero) (mul_pos hv ha).le)

variable {a W C L D J K F s : ℝ}

lemma WidthRange.size (h : WidthRange S a W C L D J K F s) {y : ℝ}
    (hy : y ≤ W*s^2) : 1+4*y ≤ F*s^2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h.size_scale (sq_nonneg _))
  linarith only [hy,one_le_pow₀ h.width (n:=2)]

lemma WidthRange.threshold (h : WidthRange S a W C L D J K F s) :
    32 * (N*S.V.cT) * (Real.sqrt (N*S.V.cT*W) * s) ≤ (s/2)^2 := by
  have hs := h.width
  linarith only [mul_le_mul_of_nonneg_right h.derivative (show 0 ≤ s by linarith)]

end Casimir

end Kpz.ThermalRegister
