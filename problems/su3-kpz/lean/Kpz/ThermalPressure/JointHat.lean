import Kpz.ThermalPressure.JointMomentum
import Kpz.ThermalPressure.JointArc

/-!
# The arc of a momentum hat

A hat of half width `h ≤ 1` in the momentum angle vanishes off the event where
the angle is within `h` of the centre `k₀`. This event is an arc in the sense of
the window estimates, of chordal radius `h`, with gradient bound `‖k₀‖ + h`,
where `‖k₀‖` is the distance of the centre to zero on the circle.

On the interval of length `h` about `k₀` the hat is at least one half, so means over
momentum intervals are bounded by hat-weighted means.
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut
open scoped Topology BigOperators ComplexConjugate InnerProductSpace ENNReal NNReal

namespace Kpz.ThermalPressure

open ThermalTransport

namespace Joint

/-- The chord of the unit circle is at most the arc length. -/
lemma fourier_chord (a : AddCircle (2*π)) : ‖1 - fourier 1 a‖ ≤ ‖a‖ := by
  induction a using QuotientAddGroup.induction_on with
  | H x =>
  set n := round ((2*π)⁻¹ * x)
  have hp : (2*π) ≠ 0 := by positivity
  have hq : ((x : ℝ) : AddCircle (2*π)) = ((x - n * (2*π) : ℝ) : AddCircle (2*π)) := by
    rw [AddCircle.coe_sub,sub_eq_self.mpr]
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨n,by simp⟩
  change ‖1 - fourier 1 ((x : ℝ) : AddCircle (2*π))‖ ≤ ‖((x : ℝ) : AddCircle (2*π))‖
  rw [AddCircle.norm_eq,hq,fourier_coe_apply]
  have h₁ : 2 * (π:ℂ) * Complex.I * ((1:ℤ):ℂ) * ((x - n * (2*π) : ℝ) : ℂ) / ((2*π:ℝ):ℂ) =
      Complex.I * ((x - n * (2*π) : ℝ) : ℂ) := by
    push_cast; field_simp
  rw [h₁,norm_sub_rev]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq (by
    rw [Real.norm_eq_abs]))

/-- Conversely the chord is at least `2/π` times the arc length. -/
lemma chord_lower (a : AddCircle (2*π)) : 2/π * ‖a‖ ≤ ‖1 - fourier 1 a‖ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
  set y := x - round ((2*π)⁻¹ * x) * (2*π) with hy
  have hp : (0:ℝ) < 2*π := by positivity
  have hyx : ((y : ℝ) : AddCircle (2*π)) = ((x : ℝ) : AddCircle (2*π)) := by
    rw [hy, AddCircle.coe_sub]
    have : ((round ((2*π)⁻¹ * x) * (2*π) : ℝ) : AddCircle (2*π)) = 0 := by
      rw [← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
    rw [this, sub_zero]
  have hya : |y| ≤ π := by
    have h1 : y = 2*π * ((2*π)⁻¹ * x - round ((2*π)⁻¹ * x)) := by
      rw [hy]; field_simp
    rw [h1, abs_mul, abs_of_pos hp]
    have := abs_sub_round ((2*π)⁻¹ * x)
    nlinarith
  change 2/π * ‖((x:ℝ) : AddCircle (2*π))‖ ≤ ‖1 - fourier 1 ((x:ℝ) : AddCircle (2*π))‖
  rw [← hyx, (AddCircle.norm_coe_eq_abs_iff (p := 2*π) hp.ne').mpr (by rw [abs_of_pos hp]; linarith),
    fourier_coe_apply]
  have e : 2 * ↑π * Complex.I * ((1:ℤ):ℂ) * ↑y / ↑(2*π) = Complex.I * y := by
    push_cast; field_simp
  rw [e, norm_sub_rev, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_two]
  have hs : 2/π * (|y|/2) ≤ |Real.sin (y/2)| := by
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by rw [abs_of_nonneg h] at hya; linarith))]
      exact Real.mul_le_sin (by linarith) (by rw [abs_of_nonneg h] at hya; linarith)
    · rw [abs_of_nonpos h, abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith)
        (by rw [abs_of_nonpos h] at hya; linarith))]
      have := Real.mul_le_sin (x := -y/2) (by linarith) (by rw [abs_of_nonpos h] at hya; linarith)
      rw [show -y/2 = -(y/2) by ring, Real.sin_neg] at this
      linarith
  linarith

/-- An interval of length `ℓ ≤ 1` about `k₀` contains a point whose distance to zero is at
least a third of `‖k₀‖ + ℓ`. -/
lemma arc_witness (k₀ : ℝ) {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ : ℓ ≤ 1) :
    ∃ k ∈ Set.Icc (k₀ - ℓ/2) (k₀ + ℓ/2),
      ‖(k₀ : AddCircle (2*π))‖ + ℓ ≤ 3 * ‖(k : AddCircle (2*π))‖ := by
  have hp : (0:ℝ) < 2*π := by positivity
  by_cases h : ℓ/2 ≤ ‖(k₀ : AddCircle (2*π))‖
  · exact ⟨k₀, ⟨by linarith, by linarith⟩, by linarith⟩
  rw [not_le] at h
  set y := k₀ - round ((2*π)⁻¹ * k₀) * (2*π) with hy
  have hyx : ((y : ℝ) : AddCircle (2*π)) = ((k₀ : ℝ) : AddCircle (2*π)) := by
    rw [hy, AddCircle.coe_sub]
    have : ((round ((2*π)⁻¹ * k₀) * (2*π) : ℝ) : AddCircle (2*π)) = 0 := by
      rw [← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
    rw [this, sub_zero]
  have hyn : ‖(k₀ : AddCircle (2*π))‖ = |y| := by rw [AddCircle.norm_eq, ← hy]
  have hπ := Real.pi_gt_three
  rcases le_total 0 y with hy0 | hy0
  · refine ⟨k₀ + ℓ/2, ⟨by linarith, le_rfl⟩, ?_⟩
    have hk : (((k₀ + ℓ/2 : ℝ)) : AddCircle (2*π)) = ((y + ℓ/2 : ℝ) : AddCircle (2*π)) := by
      rw [AddCircle.coe_add, AddCircle.coe_add, hyx]
    rw [hk, hyn, (AddCircle.norm_coe_eq_abs_iff (p := 2*π) (x := y + ℓ/2) hp.ne').mpr ?_, abs_of_nonneg hy0,
      abs_of_nonneg (by linarith)]
    · rw [hyn, abs_of_nonneg hy0] at h; linarith
    · rw [hyn, abs_of_nonneg hy0] at h
      rw [abs_of_nonneg (by linarith), abs_of_pos hp]; linarith
  · refine ⟨k₀ - ℓ/2, ⟨le_rfl, by linarith⟩, ?_⟩
    have hk : (((k₀ - ℓ/2 : ℝ)) : AddCircle (2*π)) = ((y - ℓ/2 : ℝ) : AddCircle (2*π)) := by
      rw [AddCircle.coe_sub, AddCircle.coe_sub, hyx]
    rw [hk, hyn, (AddCircle.norm_coe_eq_abs_iff (p := 2*π) (x := y - ℓ/2) hp.ne').mpr ?_, abs_of_nonpos hy0,
      abs_of_nonpos (by linarith)]
    · rw [hyn, abs_of_nonpos hy0] at h; linarith
    · rw [hyn, abs_of_nonpos hy0] at h
      rw [abs_of_nonpos (by linarith), abs_of_pos hp]; linarith

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type*} {R : ι → H →L[ℂ] H} {E : Equilibrium H}
  {ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} [MeasurableSpace X] [BorelSpace X]

/-- The event where the momentum angle is within `h` of `k₀`. -/
def Model.hatSet (A : Model E R ρ) (k₀ h : ℝ) : Set X :=
  {x | ‖A.angle x - (k₀ : AddCircle (2*π))‖ < h}

lemma fourier_one_add (a b : AddCircle (2*π)) :
    fourier 1 (a + b) = fourier 1 a * fourier 1 b := by
  simp_rw [fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul]

lemma ph_fourier (k : ℝ) : Kpz.Setting.ph k 1 = fourier 1 (((-k : ℝ)) : AddCircle (2*π)) := by
  rw [fourier_coe_apply,Kpz.Setting.ph]
  congr 1
  push_cast
  field_simp

omit [CompactSpace X] [T2Space X] in
/-- The support of a hat is an arc. -/
theorem Model.hat_arc (A : Model E R ρ) {k₀ h : ℝ} (hh : 0 < h) (h₁ : h ≤ 1) :
    Arc A (A.hatSet k₀ h) k₀ h (‖(k₀ : AddCircle (2*π))‖ + h) := by
  have hk : ‖(((-k₀ : ℝ)) : AddCircle (2*π))‖ = ‖(k₀ : AddCircle (2*π))‖ := by
    rw [AddCircle.coe_neg,norm_neg]
  refine ⟨measurableSet_lt ((A.angle_measurable.sub_const _).norm) measurable_const,hh,h₁,
    ?_,fun y hy => ?_,fun y hy => ?_⟩
  · rw [ph_fourier]
    exact (fourier_chord _).trans (by rw [hk]; linarith)
  · rw [ph_fourier,← A.fourier_angle 1 y,← fourier_one_add,AddCircle.coe_neg,neg_add_eq_sub]
    exact ((fourier_chord _).trans hy.le)
  · rw [Model.delta,← A.fourier_angle (-1) y,_root_.fourier_neg]
    have h₂ : ‖1 - conj (fourier 1 (A.angle y))‖ = ‖1 - fourier 1 (A.angle y)‖ := by
      rw [← Complex.norm_conj,map_sub,map_one,Complex.conj_conj]
    rw [h₂]
    refine (fourier_chord _).trans ?_
    have h₃ := norm_add_le (A.angle y - (k₀ : AddCircle (2*π))) (k₀ : AddCircle (2*π))
    rw [sub_add_cancel] at h₃
    have : ‖A.angle y - (k₀ : AddCircle (2*π))‖ < h := hy
    linarith

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
/-- A hat vanishes off its arc. -/
theorem Model.bump_zero (A : Model E R ρ) {k₀ h : ℝ} (hh : 0 < h) {x : X}
    (hx : x ∉ A.hatSet k₀ h) : (A.bump k₀ h x : ENNReal) = 0 := by
  rw [ENNReal.coe_eq_zero]
  by_contra hc
  exact hx (A.bump_support hh hc)

/-- The event where the momentum angle lies in the closed interval of length `ℓ` about `k₀`. -/
def Model.interval (A : Model E R ρ) (k₀ ℓ : ℝ) : Set X :=
  {x | ‖A.angle x - (k₀ : AddCircle (2*π))‖ ≤ ℓ/2}

omit [CompactSpace X] [T2Space X] in
theorem Model.interval_measurable (A : Model E R ρ) (k₀ ℓ : ℝ) :
    MeasurableSet (A.interval k₀ ℓ) :=
  measurableSet_le ((A.angle_measurable.sub_const _).norm) measurable_const

omit [CompactSpace X] [T2Space X] in
/-- On the interval of length `ℓ` about `k₀` the hat of half width `ℓ` is at least one half. -/
theorem Model.restrict_le_bump (A : Model E R ρ) {k₀ ℓ : ℝ} (hℓ : 0 < ℓ) (μ : Measure X) :
    μ.restrict (A.interval k₀ ℓ) ≤ (2:ℝ≥0∞) • μ.withDensity (fun x => A.bump k₀ ℓ x) := by
  have hm : Measurable fun x => (A.bump k₀ ℓ x : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (A.bump_measurable k₀ ℓ)
  rw [← withDensity_indicator_one (A.interval_measurable k₀ ℓ), ← withDensity_smul _ hm]
  refine withDensity_mono (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ A.interval k₀ ℓ
  · rw [Set.indicator_of_mem hx, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
    have hb : (1/2 : ℝ) ≤ (A.bump k₀ ℓ x : ℝ) := by
      change (1/2:ℝ) ≤ max 0 (1 - ‖A.angle x - (k₀ : AddCircle (2*π))‖/ℓ)
      have : ‖A.angle x - (k₀ : AddCircle (2*π))‖/ℓ ≤ 1/2 := by
        rw [div_le_iff₀ hℓ]; have := hx; simp only [Model.interval, Set.mem_ofPred_eq] at this
        linarith
      exact le_max_of_le_right (by linarith)
    have h2 : (1:ℝ≥0) ≤ 2 * A.bump k₀ ℓ x := by
      rw [← NNReal.coe_le_coe]; push_cast; linarith
    calc (1:ℝ≥0∞) = ((1:ℝ≥0) : ℝ≥0∞) := rfl
      _ ≤ ((2 * A.bump k₀ ℓ x : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr h2
      _ = 2 * (A.bump k₀ ℓ x : ℝ≥0∞) := by push_cast; rfl
  · rw [Set.indicator_of_notMem hx]; exact zero_le

omit [CompactSpace X] [T2Space X] in
/-- A function integrable for the hat-weighted law is integrable on the interval. -/
theorem Model.interval_integrable (A : Model E R ρ) {k₀ ℓ : ℝ} (hℓ : 0 < ℓ) {μ : Measure X}
    {f : X → ℝ} (hf : Integrable f (μ.withDensity (fun x => A.bump k₀ ℓ x))) :
    IntegrableOn f (A.interval k₀ ℓ) μ :=
  (hf.smul_measure (by norm_num : (2:ℝ≥0∞) ≠ ∞)).mono_measure (A.restrict_le_bump hℓ μ)

omit [CompactSpace X] [T2Space X] in
/-- The mean of a nonnegative function over a momentum interval is at most twice its
hat-weighted mean. -/
theorem Model.interval_integral_le (A : Model E R ρ) {k₀ ℓ : ℝ} (hℓ : 0 < ℓ) {μ : Measure X}
    {f : X → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f (μ.withDensity (fun x => A.bump k₀ ℓ x))) :
    ∫ x in A.interval k₀ ℓ, f x ∂μ ≤ 2 * ∫ x, f x ∂(μ.withDensity (fun x => A.bump k₀ ℓ x)) := by
  have hle := A.restrict_le_bump (k₀ := k₀) hℓ μ
  have h2 : Integrable f ((2:ℝ≥0∞) • μ.withDensity (fun x => A.bump k₀ ℓ x)) :=
    hf.smul_measure (by norm_num)
  refine (integral_mono_measure hle (ae_of_all _ hf0) h2).trans (le_of_eq ?_)
  rw [integral_smul_measure, smul_eq_mul]
  norm_num

end Joint

end Kpz.ThermalPressure
