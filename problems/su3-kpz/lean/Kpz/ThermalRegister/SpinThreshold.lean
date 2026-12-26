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

/-- Conditions on the width `s` and on the angle `γ` of the rapidity. At zero rapidity `γ = 1`
and they are lower bounds on the width alone. -/
structure WidthRange (S : Setting N d) (a W C L D J K F s γ : ℝ) : Prop where
  width : 1 ≤ s
  nonneg : 0 ≤ γ
  bounded : γ ≤ 1
  edge : 2*C ≤ s
  bands : 4*D ≤ s
  coefficient : (16*(N*S.V.cT))^2 ≤ γ^2*(S.V.cT*(a*s^2))
  derivative : 512*(N*S.V.cT)*Real.sqrt (N*S.V.cT*W) ≤ γ*s
  drift : 2*(4*J*driftConstant S C L D*W + S.V.cT*K) ≤
    s*(S.V.cT * (γ^3/32*degreeRate S a W)^2)
  positive : 1 ≤ F
  variance_scale : 16*W ≤ F*(S.V.cT*γ^2)
  drift_scale : 2*J ≤ F*(S.V.cT*(γ^3/32*degreeRate S a W)^2)
  error_scale : driftConstant S C L D ≤ F
  size_scale : 1+4*W ≤ F
  time_scale : factor F (jumpFactor S)*F ≤ s

/-- A width which is at least a fixed multiple of a power of the inverse angle suffices.
The constant `F` grows as the sixth power of the inverse angle. -/
theorem width_range (S : Setting N d) {a W : ℝ} (ha : 0 < a) (hw : 0 < W)
    (C L D J K : ℝ) (hJ : 0 ≤ J) (hK : 0 ≤ K) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    ∃ F T : ℝ, 1 ≤ F ∧ 1 ≤ T ∧ ∀ s γ : ℝ, 0 ≤ s → 0 < γ → γ ≤ 1 → T ≤ s*γ^18 →
      WidthRange S a W C L D J K (F/γ^6) s γ := by
  let v := S.V.cT
  let R := degreeRate S a W
  have hv : 0 < v := S.cV_pos
  have hr : 0 < R := degreeRate_pos S ha hw
  have hn := site_positive S
  let F := max (1+4*W) (max (16*W/v) (max (2*J*1024/(v*R^2)) (driftConstant S C L D)))
  have h₁ : 1+4*W ≤ F := le_max_left _ _
  have h₂ : 16*W/v ≤ F := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : 2*J*1024/(v*R^2) ≤ F :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₄ : driftConstant S C L D ≤ F :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hf : 1 ≤ F := by linarith
  let T := 1 + 2*C + 4*D + (16*(N*v))^2/(v*a) + 512*(N*v)*Real.sqrt (N*v*W) +
    2*(4*J*driftConstant S C L D*W + v*K)*1024/(v*R^2) + factor F (jumpFactor S)*F
  have hc := driftConstant_nonneg S hC hD L
  have hz₁ : 0 ≤ (16*(N*v))^2/(v*a) := by positivity
  have hz₂ : 0 ≤ 512*(N*v)*Real.sqrt (N*v*W) := by positivity
  have hz₃ : 0 ≤ 2*(4*J*driftConstant S C L D*W + v*K)*1024/(v*R^2) := by positivity
  have hz₄ : 0 ≤ factor F (jumpFactor S)*F := by unfold factor; positivity
  refine ⟨F,T,hf,by simp only [T]; linarith,fun s γ hs hγ hγ₁ hT => ?_⟩
  simp only [T] at hT
  have hp (n : ℕ) : 0 < γ^n := pow_pos hγ n
  have hq (n : ℕ) (hn : n ≤ 18) : s*γ^18 ≤ s*γ^n :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hγ.le hγ₁ hn) hs
  have hq₀ := hq 0 (by norm_num)
  have hq₁ := hq 1 (by norm_num)
  have hq₂ := hq 2 (by norm_num)
  have hq₆ := hq 6 (by norm_num)
  rw [pow_zero,mul_one] at hq₀
  rw [pow_one] at hq₁
  have hs₁ : 1 ≤ s := by linarith
  have hF : F ≤ F/γ^6 := le_div_self (by linarith) (hp 6) (pow_le_one₀ hγ.le hγ₁)
  refine ⟨hs₁,hγ.le,hγ₁,by linarith,by linarith,?_,by linarith,?_,hf.trans hF,?_,?_,
    h₄.trans hF,h₁.trans hF,?_⟩
  · have hm := (div_le_iff₀ (mul_pos hv ha)).mp (show (16*(N*v))^2/(v*a) ≤ s*γ^2 by linarith)
    refine hm.trans ?_
    have h := mul_le_mul_of_nonneg_right (le_self_pow₀ hs₁ two_ne_zero)
      (show 0 ≤ γ^2*(v*a) by positivity)
    linarith only [h]
  · have hm := (div_le_iff₀ (by positivity : 0 < v*R^2)).mp
      (show 2*(4*J*driftConstant S C L D*W + v*K)*1024/(v*R^2) ≤ s*γ^6 by linarith)
    have he : s*(v*(γ^3/32*R)^2) = s*γ^6*(v*R^2)/1024 := by ring
    change _ ≤ s*(v*(γ^3/32*R)^2)
    rw [he]
    linarith only [hm]
  · have hm := (div_le_iff₀ hv).mp h₂
    change 16*W ≤ F/γ^6*(v*γ^2)
    rw [div_mul_eq_mul_div,le_div_iff₀ (hp 6)]
    have h := mul_le_mul_of_nonneg_right hm (sq_nonneg γ)
    have h' := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hγ.le hγ₁ (by norm_num : 2 ≤ 6))
      (by positivity : 0 ≤ 16*W)
    linarith only [h,h']
  · have hm := (div_le_iff₀ (by positivity : 0 < v*R^2)).mp h₃
    have he : F/γ^6*(v*(γ^3/32*R)^2) = F*(v*R^2)/1024 := by field_simp; ring
    change _ ≤ F/γ^6*(v*(γ^3/32*R)^2)
    rw [he]
    linarith only [hm]
  · have he : factor (F/γ^6) (jumpFactor S)*(F/γ^6) = factor F (jumpFactor S)*F/γ^18 := by
      unfold factor
      field_simp
    rw [he,div_le_iff₀ (hp 18)]
    linarith

/-- At zero rapidity a condition on the width and the angle is a lower bound on the width. -/
lemma angle_range (T : ℝ) (k : ℕ) : ∀ᶠ n : ℕ in atTop, T ≤ (n:ℝ)*angle n 0^k := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop T),
    eventually_gt_atTop 0] with n hn h₀
  rwa [angle_zero (by exact_mod_cast h₀.ne'),one_pow,mul_one]

variable {a W C L D J K F s γ : ℝ}

lemma WidthRange.size (h : WidthRange S a W C L D J K F s γ) {y : ℝ}
    (hy : y ≤ W*s^2) : 1+4*y ≤ F*s^2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h.size_scale (sq_nonneg _))
  linarith only [hy,one_le_pow₀ h.width (n:=2)]

lemma WidthRange.threshold (h : WidthRange S a W C L D J K F s γ) :
    128 * (N*S.V.cT) * (Real.sqrt (N*S.V.cT*W) * s) ≤ γ*(s/2)^2 := by
  have hs := h.width
  linarith only [mul_le_mul_of_nonneg_right h.derivative (show 0 ≤ s by linarith)]

end Casimir

end Kpz.ThermalRegister
