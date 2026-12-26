import Kpz.ThermalPressure.HatTwist
import Kpz.ThermalPressure.JointHat
import Kpz.ThermalPressure.JointSine

/-!
# A hat in the phase of one row

On the spectrum a row acts by a unit phase `exp (i θ)` with `-π < θ ≤ π`. A hat in `θ` whose
support stays inside this period, multiplied by `exp (i τ θ)` for a real `τ`, is a uniform limit
of combinations of integer powers of the row, even when `τ` is not an integer. The degree has
to be at least `2|τ|`, and the total weight of the coefficients is at most a constant times the
degree.

For the row at zero rapidity of a fundamental site the angle `θ` is minus the momentum
conjugate to the shift by one site. The powers of the row therefore replace the exponentials of
the static frequency.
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

/-- The phase of a row, between `-π` and `π`. -/
def Model.rowArg (A : Model E R ρ) (j : ι) (x : X) : ℝ := Complex.arg (A.row j x)

omit [CompactSpace X] [T2Space X] in
lemma Model.fourier_rowArg (A : Model E R ρ) (j : ι) (n : ℤ) (x : X) :
    fourier n (A.rowArg j x : AddCircle (2*π)) = A.row j x ^ n := by
  rw [Model.rowArg,fourier_coe_apply]
  have h₁ : (2 * π * Complex.I * n * (Complex.arg (A.row j x) : ℂ) / (2*π:ℝ)) =
      n * (Complex.arg (A.row j x) * Complex.I) := by
    push_cast; field_simp
  rw [h₁,Complex.exp_int_mul]
  congr 1
  have h₂ := Complex.norm_mul_exp_arg_mul_I (A.row j x)
  rw [A.row_unit,Complex.ofReal_one,one_mul] at h₂
  exact h₂

/-- A hat of half width `h` in the phase of a row, centred at `k₀`. -/
def Model.rowBump (A : Model E R ρ) (j : ι) (k₀ h : ℝ) (x : X) : NNReal :=
  ⟨max 0 (1 - |A.rowArg j x - k₀|/h),le_max_left _ _⟩

omit [CompactSpace X] [T2Space X] in
theorem Model.rowBump_le_one (A : Model E R ρ) (j : ι) {k₀ h : ℝ} (hh : 0 < h) (x : X) :
    A.rowBump j k₀ h x ≤ 1 := by
  change max 0 (1 - |A.rowArg j x - k₀|/h) ≤ 1
  refine max_le zero_le_one ?_
  have : 0 ≤ |A.rowArg j x - k₀|/h := by positivity
  linarith

omit [CompactSpace X] [T2Space X] in
theorem Model.rowBump_support (A : Model E R ρ) (j : ι) {k₀ h : ℝ} (hh : 0 < h) {x : X}
    (hx : A.rowBump j k₀ h x ≠ 0) : |A.rowArg j x - k₀| < h := by
  by_contra hc
  apply hx
  apply NNReal.eq
  change max 0 (1 - |A.rowArg j x - k₀|/h) = 0
  refine max_eq_left ?_
  rw [sub_nonpos,le_div_iff₀ hh]
  linarith

omit [CompactSpace X] [T2Space X] in
theorem Model.rowArg_measurable [MeasurableSpace X] [BorelSpace X] (A : Model E R ρ) (j : ι) :
    Measurable (A.rowArg j) :=
  Complex.measurable_arg.comp (A.row j).continuous.measurable

omit [CompactSpace X] [T2Space X] in
theorem Model.rowBump_measurable [MeasurableSpace X] [BorelSpace X] (A : Model E R ρ) (j : ι)
    (k₀ h : ℝ) : Measurable (A.rowBump j k₀ h) := by
  have : Measurable fun x => max 0 (1 - |A.rowArg j x - k₀|/h) :=
    measurable_const.max (measurable_const.sub
      ((continuous_abs.measurable.comp ((A.rowArg_measurable j).sub_const _)).div_const _))
  exact this.subtype_mk

omit [CompactSpace X] [T2Space X] in
/-- The hat times the plane wave in the phase of the row is the twisted hat on the circle. -/
theorem Model.rowBump_wave (A : Model E R ρ) (j : ι) {k₀ h : ℝ} (τ : ℝ) (hh : 0 < h)
    (hk : |k₀| + h ≤ π) (x : X) :
    ((A.rowBump j k₀ h x : ℝ) : ℂ) * Complex.exp (Complex.I * ((τ * A.rowArg j x : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((τ * k₀ : ℝ) : ℂ)) *
        twist h τ hh (by linarith [abs_nonneg k₀])
          ((A.rowArg j x - k₀ : ℝ) : AddCircle (2*π)) := by
  have hπ : h ≤ π := by linarith [abs_nonneg k₀]
  set y := A.rowArg j x - k₀ with hy
  have ha : |A.rowArg j x| ≤ π := Complex.abs_arg_le_pi _
  have hexp : Complex.exp (Complex.I * ((τ * A.rowArg j x : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((τ * k₀ : ℝ) : ℂ)) * Complex.exp (Complex.I * τ * y) := by
    rw [← Complex.exp_add]; congr 1; rw [hy]; push_cast; ring
  have hb : ((A.rowBump j k₀ h x : ℝ) : ℂ) = ((max 0 (1 - |y|/h) : ℝ) : ℂ) := rfl
  by_cases hl : |y| ≤ π
  · rw [twist_coe hh hπ hl,waveHat,hb,hexp]
    ring
  · rw [not_le] at hl
    have h₀ : ((max 0 (1 - |y|/h) : ℝ) : ℂ) = 0 := by
      rw [max_eq_left (by rw [sub_nonpos,le_div_iff₀ hh]; linarith),Complex.ofReal_zero]
    have hy₂ : |y| ≤ π + |k₀| := (abs_sub _ _).trans (by linarith)
    -- the representative of `y` in the period has modulus at least `h`
    obtain ⟨z,hz,hz₁,hz₂⟩ : ∃ z : ℝ, ((y : ℝ) : AddCircle (2*π)) = ((z : ℝ) : AddCircle (2*π)) ∧
        |z| ≤ π ∧ h ≤ |z| := by
      rcases le_total 0 y with h₁ | h₁
      · rw [abs_of_nonneg h₁] at hl hy₂
        refine ⟨y - 2*π,?_,?_,?_⟩
        · have h₂ := AddCircle.coe_add_period (2*π) (y - 2*π)
          rwa [sub_add_cancel] at h₂
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonpos h₁] at hl hy₂
        refine ⟨y + 2*π,?_,?_,?_⟩
        · exact (AddCircle.coe_add_period (2*π) y).symm
        · rw [abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
    rw [hz,twist_coe hh hπ hz₁,waveHat_zero hh hz₂,hb,h₀,zero_mul,mul_zero]

/-- The coefficients of the polynomial in one row approximating the hat times a plane wave. -/
def rowCoeff (k₀ h τ : ℝ) (n : ℤ) : ℂ :=
  Complex.exp (Complex.I * ((τ * k₀ : ℝ) : ℂ)) *
    ((waveCoeff h (n-τ) : ℂ) * conj (fourier n (k₀ : AddCircle (2*π))))

lemma rowCoeff_norm (k₀ h τ : ℝ) (n : ℤ) : ‖rowCoeff k₀ h τ n‖ = ‖(waveCoeff h (n-τ) : ℂ)‖ := by
  rw [rowCoeff,norm_mul,norm_mul,Complex.norm_conj,fourier_norm_apply,mul_one,mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I,one_mul]

/-- The polynomial in one row approximating the hat times a plane wave. -/
def Model.rowWave (A : Model E R ρ) (j : ι) (k₀ h τ : ℝ) (L : ℕ) (x : X) : ℂ :=
  ∑ n ∈ Finset.Icc (-(L:ℤ)) L, rowCoeff k₀ h τ n * A.row j x ^ n

omit [CompactSpace X] [T2Space X] in
/-- The hat times a plane wave in the phase of a row is approximated uniformly by a polynomial
in the row and its adjoint. -/
theorem Model.rowBump_truncate (A : Model E R ρ) (j : ι) {k₀ h τ : ℝ} (hh : 0 < h)
    (hk : |k₀| + h ≤ π) {L : ℕ} (hL : 2*|τ| ≤ L) (x : X) :
    ‖((A.rowBump j k₀ h x : ℝ) : ℂ) * Complex.exp (Complex.I * ((τ * A.rowArg j x : ℝ) : ℂ)) -
      A.rowWave j k₀ h τ L x‖ ≤ 8 / (π * h) * ((4:ℝ)/((L:ℝ)+1)) := by
  have hπ : h ≤ π := by linarith [abs_nonneg k₀]
  have he (n : ℤ) : rowCoeff k₀ h τ n * A.row j x ^ n =
      Complex.exp (Complex.I * ((τ * k₀ : ℝ) : ℂ)) * ((waveCoeff h (n-τ) : ℂ) *
        fourier n ((A.rowArg j x - k₀ : ℝ) : AddCircle (2*π))) := by
    have h₁ : fourier n ((A.rowArg j x - k₀ : ℝ) : AddCircle (2*π)) =
        fourier n (A.rowArg j x : AddCircle (2*π)) * conj (fourier n (k₀ : AddCircle (2*π))) := by
      rw [AddCircle.coe_sub,fourier_apply,fourier_apply,fourier_apply,smul_sub,sub_eq_add_neg,
        AddCircle.toCircle_add,Circle.coe_mul,← fourier_apply,← fourier_apply,← fourier_neg']
    rw [h₁,A.fourier_rowArg,rowCoeff]
    ring
  rw [A.rowBump_wave j τ hh hk x,Model.rowWave]
  simp only [he]
  rw [← Finset.mul_sum,← mul_sub,norm_mul,mul_comm Complex.I,Complex.norm_exp_ofReal_mul_I,one_mul]
  exact twist_truncate hh hπ hL _

omit [CompactSpace X] [T2Space X] in
theorem Model.rowWave_poly (A : Model E R ρ) (j : ι) {k₀ h τ : ℝ} (hh : 0 < h) (L : ℕ) :
    A.IsPoly L ((2*L+1)*h) (A.rowWave j k₀ h τ L) := by
  have hs : ∀ s : Finset ℤ, (∀ n ∈ s, n.natAbs ≤ L) →
      A.IsPoly L (∑ n ∈ s, ‖rowCoeff k₀ h τ n‖)
        (fun x => ∑ n ∈ s, rowCoeff k₀ h τ n * A.row j x ^ n) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      have := (IsPoly.const (A := A) (0:ℂ)).mono (Nat.zero_le L) (le_of_eq norm_zero)
      simpa using this
    | insert n s hn ih =>
      intro hs
      have h₁ := ((IsPoly.row (A := A) j).zpow (A.row_unit j) n).smul (rowCoeff k₀ h τ n)
      have h₂ := h₁.mono (k' := L) (by simpa using hs n (Finset.mem_insert_self n s))
        (le_of_eq (mul_one _))
      have h₃ := h₂.add (ih fun i hi => hs i (Finset.mem_insert_of_mem hi))
      rw [Finset.sum_insert hn]
      exact h₃.congr fun x => by rw [Finset.sum_insert hn]
  refine ((hs (Finset.Icc (-(L:ℤ)) L) fun n hn => ?_).mono le_rfl ?_)
  · have := Finset.mem_Icc.mp hn
    omega
  · simp only [rowCoeff_norm]
    exact waveCoeff_sum hh L

/-- The event where minus the phase of the row lies in the closed interval of length `ℓ` about
`k₀`. For the row at zero rapidity of a fundamental site, minus the phase is the momentum
conjugate to the shift by one site. -/
def Model.rowInterval (A : Model E R ρ) (j : ι) (k₀ ℓ : ℝ) : Set X :=
  {x | |-A.rowArg j x - k₀| ≤ ℓ/2}

variable [MeasurableSpace X] [BorelSpace X]

omit [CompactSpace X] [T2Space X] in
theorem Model.rowInterval_measurable (A : Model E R ρ) (j : ι) (k₀ ℓ : ℝ) :
    MeasurableSet (A.rowInterval j k₀ ℓ) :=
  measurableSet_le (continuous_abs.measurable.comp ((A.rowArg_measurable j).neg.sub_const _))
    measurable_const

omit [CompactSpace X] [T2Space X] in
/-- On the interval of length `ℓ` about `k₀` the hat of half width `ℓ` is at least one half. -/
theorem Model.restrict_le_rowBump (A : Model E R ρ) (j : ι) {k₀ ℓ : ℝ} (hℓ : 0 < ℓ)
    (μ : Measure X) : μ.restrict (A.rowInterval j k₀ ℓ) ≤
      (2:ENNReal) • μ.withDensity (fun x => A.rowBump j (-k₀) ℓ x) := by
  have hm : Measurable fun x => (A.rowBump j (-k₀) ℓ x : ENNReal) :=
    measurable_coe_nnreal_ennreal.comp (A.rowBump_measurable j (-k₀) ℓ)
  rw [← withDensity_indicator_one (A.rowInterval_measurable j k₀ ℓ), ← withDensity_smul _ hm]
  refine withDensity_mono (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ A.rowInterval j k₀ ℓ
  · rw [Set.indicator_of_mem hx, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
    have hb : (1/2 : ℝ) ≤ (A.rowBump j (-k₀) ℓ x : ℝ) := by
      change (1/2:ℝ) ≤ max 0 (1 - |A.rowArg j x - -k₀|/ℓ)
      have h₀ : |A.rowArg j x - -k₀| ≤ ℓ/2 := by
        have h₁ : |-A.rowArg j x - k₀| ≤ ℓ/2 := hx
        rwa [show -A.rowArg j x - k₀ = -(A.rowArg j x - -k₀) by ring,abs_neg] at h₁
      have : |A.rowArg j x - -k₀|/ℓ ≤ 1/2 := by
        rw [div_le_iff₀ hℓ]; linarith
      exact le_max_of_le_right (by linarith)
    have h2 : (1:NNReal) ≤ 2 * A.rowBump j (-k₀) ℓ x := by
      rw [← NNReal.coe_le_coe]; push_cast; linarith
    calc (1:ENNReal) = ((1:NNReal) : ENNReal) := rfl
      _ ≤ ((2 * A.rowBump j (-k₀) ℓ x : NNReal) : ENNReal) := ENNReal.coe_le_coe.mpr h2
      _ = 2 * (A.rowBump j (-k₀) ℓ x : ENNReal) := by push_cast; rfl
  · rw [Set.indicator_of_notMem hx]; exact zero_le

omit [CompactSpace X] [T2Space X] in
/-- A function integrable for the hat-weighted law is integrable on the interval, and the mean of
its modulus over the interval is at most twice the hat-weighted mean. -/
theorem Model.rowInterval_le (A : Model E R ρ) (j : ι) {k₀ ℓ : ℝ} (hℓ : 0 < ℓ) {μ : Measure X}
    {f : X → ℝ} (hf : Integrable f (μ.withDensity (fun x => A.rowBump j (-k₀) ℓ x))) :
    IntegrableOn f (A.rowInterval j k₀ ℓ) μ ∧
    ∫ x in A.rowInterval j k₀ ℓ, |f x| ∂μ ≤
      2 * ∫ x, |f x| ∂(μ.withDensity (fun x => A.rowBump j (-k₀) ℓ x)) := by
  have hle := A.restrict_le_rowBump j (k₀ := k₀) hℓ μ
  refine ⟨(hf.smul_measure (by norm_num : (2:ENNReal) ≠ ⊤)).mono_measure hle,?_⟩
  have h2 : Integrable (fun x => |f x|)
      ((2:ENNReal) • μ.withDensity (fun x => A.rowBump j (-k₀) ℓ x)) :=
    hf.abs.smul_measure (by norm_num)
  refine (integral_mono_measure hle (ae_of_all _ fun x => abs_nonneg _) h2).trans (le_of_eq ?_)
  rw [integral_smul_measure, smul_eq_mul]
  norm_num

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
/-- When the `m`-th power of a row is the inverse translation, the momentum angle of the
translations is `-m` times the phase of the row. -/
theorem Model.angle_row (A : Model E R ρ) (j : ι) {m : ℕ} {x : X}
    (hz : A.row j x ^ m = A.space (-1) x) :
    A.angle x = ((-(m * A.rowArg j x) : ℝ) : AddCircle (2*π)) := by
  have h₁ : fourier (-1) (A.angle x) = fourier (m:ℤ) (A.rowArg j x : AddCircle (2*π)) := by
    rw [A.fourier_angle,A.fourier_rowArg,zpow_natCast,hz]
  rw [fourier_apply,fourier_apply] at h₁
  have h₂ := AddCircle.injective_toCircle (T := 2*π) (by positivity) (Subtype.ext h₁)
  rw [neg_one_zsmul,neg_eq_iff_eq_neg] at h₂
  rw [h₂,AddCircle.coe_neg,natCast_zsmul,← nsmul_eq_mul,AddCircle.coe_nsmul]

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
/-- The hat in the phase of the row vanishes off an arc of momenta of the translations. -/
theorem Model.rowBump_arc (A : Model E R ρ) (j : ι) {m : ℕ} (hm : 0 < m) {x : X} {k₀ ℓ : ℝ}
    (hℓ : 0 < ℓ) (hz : A.row j x ^ m = A.space (-1) x) (hx : x ∉ A.hatSet (m*k₀) (m*ℓ)) :
    (A.rowBump j (-k₀) ℓ x : ENNReal) = 0 := by
  rw [ENNReal.coe_eq_zero]
  by_contra hc
  have h₁ := A.rowBump_support j hℓ hc
  apply hx
  change ‖A.angle x - ((m*k₀ : ℝ) : AddCircle (2*π))‖ < m*ℓ
  rw [A.angle_row j hz,← AddCircle.coe_sub]
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  calc ‖((-(m * A.rowArg j x) - m*k₀ : ℝ) : AddCircle (2*π))‖
      ≤ |-(m * A.rowArg j x) - m*k₀| := by
        rw [AddCircle.norm_eq]
        have := round_le ((2*π)⁻¹ * (-(m * A.rowArg j x) - m*k₀)) 0
        have h₃ : (0:ℝ) < 2*π := by positivity
        have e (n : ℤ) : |-(m * A.rowArg j x) - m*k₀ - n * (2*π)| =
            (2*π) * |(2*π)⁻¹ * (-(m * A.rowArg j x) - m*k₀) - n| := by
          rw [← abs_of_pos h₃,← abs_mul,abs_of_pos h₃]
          congr 1
          field_simp
        have e₀ := e 0
        rw [e]
        simp only [Int.cast_zero,zero_mul,sub_zero] at e₀ this
        rw [e₀]
        exact mul_le_mul_of_nonneg_left this h₃.le
    _ = m * |A.rowArg j x - -k₀| := by
        rw [show -(m * A.rowArg j x) - m*k₀ = -(m*(A.rowArg j x - -k₀)) by ring,abs_neg,abs_mul,
          abs_of_pos hm']
    _ < m*ℓ := by gcongr

end Joint

end Kpz.ThermalPressure
