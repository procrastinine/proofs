import Kpz.ThermalPressure.JointAbel
import Kpz.ThermalPressure.HatSeries

/-!
# Momentum bumps on the spectrum

The translations act on the spectrum by the powers of one unit phase, the
momentum phase. A hat in the momentum angle is therefore a uniform limit
of finite combinations of translations, with nonnegative coefficients of
total sum at most one and an explicit error.
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut
open scoped Topology BigOperators ComplexConjugate InnerProductSpace

namespace Kpz.ThermalPressure

open ThermalTransport

namespace Joint

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type*} {R : ι → H →L[ℂ] H} {E : Equilibrium H}
  {ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)}

omit [CompactSpace X] [T2Space X] in
theorem Model.space_add (A : Model E R ρ) (m n : ℤ) : A.space (m + n) = A.space m * A.space n := by
  apply A.faithful
  rw [map_mul,A.shift,A.shift,A.shift]
  ext v
  change E.T (m+n) v = E.T m (E.T n v)
  rw [E.add]

omit [CompactSpace X] [T2Space X] in
theorem Model.space_zero (A : Model E R ρ) : A.space 0 = 1 := by
  apply A.faithful
  rw [map_one,A.shift]
  ext v
  change E.T 0 v = v
  exact E.zero v

omit [CompactSpace X] [T2Space X] in
/-- The translations act by the powers of the momentum phase. -/
theorem Model.space_apply (A : Model E R ρ) (m : ℤ) (x : X) :
    A.space m x = (A.space 1 x) ^ m := by
  have hz : A.space 1 x ≠ 0 := by
    intro h; have := A.space_unit 1 x; rw [h,norm_zero] at this; exact zero_ne_one this
  induction m using Int.induction_on with
  | zero => rw [A.space_zero,zpow_zero]; rfl
  | succ n ih =>
    rw [A.space_add,ContinuousMap.mul_apply,ih,zpow_add_one₀ hz]
  | pred n ih =>
    have h₁ := A.space_add (-(n:ℤ) - 1) 1
    rw [sub_add_cancel,ContinuousMap.ext_iff] at h₁
    have h₂ := h₁ x
    rw [ContinuousMap.mul_apply,ih] at h₂
    rw [zpow_sub_one₀ hz]
    field_simp
    exact h₂.symm

/-- The momentum angle of a point of the spectrum. -/
def Model.angle (A : Model E R ρ) (x : X) : AddCircle (2*π) := (Complex.arg (A.space 1 x) : ℝ)

omit [CompactSpace X] [T2Space X] in
theorem Model.fourier_angle (A : Model E R ρ) (n : ℤ) (x : X) :
    fourier n (A.angle x) = A.space n x := by
  rw [A.space_apply,Model.angle,fourier_coe_apply]
  have h₁ : (2 * π * Complex.I * n * (Complex.arg (A.space 1 x) : ℂ) / (2*π:ℝ)) =
      n * (Complex.arg (A.space 1 x) * Complex.I) := by
    push_cast; field_simp
  rw [h₁,Complex.exp_int_mul]
  congr 1
  have h₂ := Complex.norm_mul_exp_arg_mul_I (A.space 1 x)
  rw [A.space_unit,Complex.ofReal_one,one_mul] at h₂
  exact h₂


/-- A hat of half width `h` in the momentum angle, centred at `k₀`. -/
def Model.bump (A : Model E R ρ) (k₀ h : ℝ) (x : X) : NNReal :=
  ⟨max 0 (1 - ‖A.angle x - (k₀ : AddCircle (2*π))‖/h),le_max_left _ _⟩

omit [CompactSpace X] [T2Space X] in
theorem Model.bump_le_one (A : Model E R ρ) {k₀ h : ℝ} (hh : 0 < h) (x : X) : A.bump k₀ h x ≤ 1 := by
  change max 0 (1 - ‖A.angle x - (k₀ : AddCircle (2*π))‖/h) ≤ 1
  refine max_le zero_le_one ?_
  have : 0 ≤ ‖A.angle x - (k₀ : AddCircle (2*π))‖/h := by positivity
  linarith

omit [CompactSpace X] [T2Space X] in
theorem Model.bump_support (A : Model E R ρ) {k₀ h : ℝ} (hh : 0 < h) {x : X}
    (hx : A.bump k₀ h x ≠ 0) : ‖A.angle x - (k₀ : AddCircle (2*π))‖ < h := by
  by_contra hc
  apply hx
  apply NNReal.eq
  change max 0 (1 - ‖A.angle x - (k₀ : AddCircle (2*π))‖/h) = 0
  refine max_eq_left ?_
  rw [sub_nonpos,le_div_iff₀ hh]
  linarith

variable [MeasurableSpace X] [BorelSpace X]

omit [CompactSpace X] [T2Space X] in
theorem Model.angle_measurable (A : Model E R ρ) : Measurable A.angle :=
  (measurable_quotient_mk' (s := QuotientAddGroup.leftRel (AddSubgroup.zmultiples (2*π)))).comp
    (Complex.measurable_arg.comp (A.space 1).continuous.measurable)

omit [CompactSpace X] [T2Space X] in
theorem Model.bump_measurable (A : Model E R ρ) (k₀ h : ℝ) : Measurable (A.bump k₀ h) := by
  have : Measurable fun x => max 0 (1 - ‖A.angle x - (k₀ : AddCircle (2*π))‖/h) :=
    measurable_const.max (measurable_const.sub
      ((A.angle_measurable.sub_const _).norm.div_const _))
  exact this.subtype_mk

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem Model.bump_hat (A : Model E R ρ) (k₀ h : ℝ) (x : X) :
    ((A.bump k₀ h x : ℝ) : ℂ) = hat h (A.angle x - (k₀ : AddCircle (2*π))) := rfl

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
/-- The bump is a uniform limit of combinations of translations. -/
theorem Model.bump_truncate (A : Model E R ρ) {k₀ h : ℝ} (hh : 0 < h) (hπ : h ≤ π) (L : ℕ)
    (x : X) : ‖((A.bump k₀ h x : ℝ) : ℂ) - ∑ n ∈ Finset.Icc (-(L:ℤ)) L,
      ((hatCoeff h n : ℂ) * conj (fourier n (k₀ : AddCircle (2*π)))) * A.space n x‖ ≤
        2 / (π * h) * ((4:ℝ)/((L:ℝ)+1)) := by
  rw [A.bump_hat]
  have he (n : ℤ) : (hatCoeff h n : ℂ) * fourier n (A.angle x - (k₀ : AddCircle (2*π))) =
      ((hatCoeff h n : ℂ) * conj (fourier n (k₀ : AddCircle (2*π)))) * A.space n x := by
    have h₁ : fourier n (A.angle x - (k₀ : AddCircle (2*π))) =
        fourier n (A.angle x) * conj (fourier n (k₀ : AddCircle (2*π))) := by
      rw [fourier_apply,fourier_apply,fourier_apply,smul_sub,sub_eq_add_neg,
        AddCircle.toCircle_add,Circle.coe_mul,← fourier_apply,← fourier_apply]
      rw [← fourier_neg']
    rw [h₁,A.fourier_angle]; ring
  simp only [← he]
  exact hat_truncate hh hπ L _

end Joint

end Kpz.ThermalPressure
