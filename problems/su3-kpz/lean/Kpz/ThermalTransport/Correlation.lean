import Kpz.ThermalTransport.Departure

/-!
# Thermal normalization and subtraction of the static correlations

The spin correlations at distinct sites can be nonzero in equilibrium.
Their sum is the susceptibility, which here is computed from the
correlations. Conservation of that sum follows from the Ward identity.
The positive Fourier kernel computes moments of the change in the spin
distribution without any pointwise sign assumption on the correlations.
-/

noncomputable section

open Filter Real MeasureTheory Set
open scoped Topology ENNReal

namespace Kpz.ThermalTransport

/-- Real symmetrized correlations at zero field, before normalization. -/
structure Correlation where
  C : ℝ → ℤ → ℝ
  summable : ∀ t, Summable (fun x : ℤ => (1 + (x:ℝ)^2) * |C t x|)
  positive : 0 < ∑' x, C 0 x

namespace Correlation

variable (Y : Correlation)

/-- The static susceptibility of the spin. -/
def χ := ∑' x : ℤ, Y.C 0 x

theorem χ_pos : 0 < Y.χ := Y.positive

/-- Signed spatial increment divided by the susceptibility. -/
def change (t : ℝ) (x : ℤ) := (Y.C t x - Y.C 0 x) / Y.χ

/-- The spatial moment $X_p^\beta(t)$ in un:eq:laws. -/
def moment (p t : ℝ) : ℝ := ∑' x : ℤ, |(x:ℝ)|^p * Y.change t x

theorem moment_eq (p t : ℝ) :
    Y.moment p t = (∑' x : ℤ, |(x:ℝ)|^p * (Y.C t x - Y.C 0 x)) / Y.χ := by
  simp_rw [moment,change,← mul_div_assoc,tsum_div_const]

/-- The real part of the space-time Fourier identity is sufficient. The order
of the spin insertions need not be interchangeable. -/
def HasTransform (S : ℝ → Measure ℝ) : Prop :=
  ∀ k t : ℝ, (∫ ω : ℝ, Real.cos (ω*t) ∂S k) =
    (∑' x : ℤ, Real.cos (k*x) * Y.C t x) / Y.χ

theorem summable_abs (t : ℝ) : Summable fun x => |Y.C t x| :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun _ =>
    le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))) (Y.summable t)

theorem summable_cos (k t : ℝ) : Summable fun x : ℤ => Real.cos (k*x) * Y.C t x :=
  Summable.of_norm_bounded (Y.summable_abs t) (fun x => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))

theorem summable_change (t : ℝ) : Summable (Y.change t) :=
  ((Y.summable_abs t).of_abs.sub (Y.summable_abs 0).of_abs).div_const _

theorem summable_cos_change (k t : ℝ) :
    Summable fun x : ℤ => Real.cos (k*x) * Y.change t x :=
  Summable.of_norm_bounded (Y.summable_change t).abs (fun x => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))

theorem summable_weighted_change (t : ℝ) :
    Summable fun x : ℤ => (1+(x:ℝ)^2) * |Y.change t x| := by
  have hhi := ((Y.summable t).add (Y.summable 0)).div_const Y.χ
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ hhi
  intro x
  dsimp only [Pi.add_apply, change]
  rw [abs_div, abs_of_pos Y.χ_pos, ← mul_div_assoc, ← mul_add]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (abs_sub _ _) (by positivity)) Y.χ_pos.le

theorem summable_moment (t : ℝ) {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) :
    Summable fun x : ℤ => |(x:ℝ)|^p * |Y.change t x| := by
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (Y.summable_weighted_change t)
  intro x
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rcases le_total |(x:ℝ)| 1 with h | h
  · exact (rpow_le_one (abs_nonneg _) h hp.le).trans (le_add_of_nonneg_right (sq_nonneg _))
  · have h' := rpow_le_rpow_of_exponent_le h hp2
    rw [rpow_two, sq_abs] at h'
    exact h'.trans (le_add_of_nonneg_left zero_le_one)

/-- No uniform bound on the spin spectrum is needed beyond the correlation
representation and summability at equilibrium. -/
theorem spin_bound {S : ℝ → Measure ℝ} (h : Y.HasTransform S) :
    ∃ B : ℝ, ∀ k, (S k).real univ ≤ B := by
  refine ⟨(∑' x : ℤ, |Y.C 0 x|) / Y.χ, fun k => ?_⟩
  have ht : (S k).real univ = (∑' x : ℤ, cos (k*x) * Y.C 0 x) / Y.χ := by
    simpa using h k 0
  rw [ht]
  refine div_le_div_of_nonneg_right
    ((Y.summable_cos k 0).tsum_le_tsum ?_ (Y.summable_abs 0)) Y.χ_pos.le
  intro x
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))

/-- Construct the pair of spectra directly from a Fourier representation
and regular current moments. -/
def spectrum {S I : ℝ → Measure ℝ} (hf : Y.HasTransform S)
    (hs : ∀ k, IsFiniteMeasure (S k)) (hi : ∀ k, IsFiniteMeasure (I k))
    (hw : ∀ k, (S k).withDensity (fun ω => ENNReal.ofReal (ω ^ 2)) =
      ENNReal.ofReal (Dk k ^ 2) • I k)
    (he : ∀ n : ℕ, ∃ M : ℝ, ∀ k, Integrable (fun ω : ℝ => |ω|^(2*n)) (I k) ∧
      (∫ ω : ℝ, |ω|^(2*n) ∂I k) ≤ M) : Spectrum where
  S := S
  I := I
  finiteS := hs
  finiteI := hi
  ward := hw
  spinBound := Y.spin_bound hf
  currentEven := he

variable {X : Spectrum}

theorem departure_eq_neg_sum (hf : Y.HasTransform X.S) (k t : ℝ) :
    X.departure k t = - ∑' x : ℤ, Real.cos (k*x) * Y.change t x := by
  have h0 : (∫ _ : ℝ, (1:ℝ) ∂X.S k) =
      (∑' x : ℤ, Real.cos (k*x) * Y.C 0 x) / Y.χ := by simpa using hf k 0
  rw [Spectrum.departure, integral_sub (integrable_const _) (X.integrable_cos k t), h0, hf k t]
  simp_rw [change, ← mul_div_assoc, mul_sub, tsum_div_const]
  rw [(Y.summable_cos k t).tsum_sub (Y.summable_cos k 0)]
  ring

theorem continuous_departure (hf : Y.HasTransform X.S) (t : ℝ) :
    Continuous fun k => X.departure k t := by
  simp_rw [Y.departure_eq_neg_sum hf]
  refine Continuous.neg (continuous_tsum (fun x => by fun_prop)
    (Y.summable_change t).abs (fun x k => ?_))
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)

/-- The spin mass at zero momentum cannot change in time. -/
theorem sum_change (hf : Y.HasTransform X.S) (t : ℝ) : ∑' x, Y.change t x = 0 := by
  have hsq : ∫ ω : ℝ, ω^2 ∂X.S 0 = 0 := by
    simpa [Dk] using setIntegral_sq_of_ward (X.ward 0) univ MeasurableSet.univ
  have hdep : X.departure 0 t ≤ 0 := by
    calc _ ≤ ∫ ω : ℝ, ω^2 * (t^2/2) ∂X.S 0 := by
           apply integral_mono (X.integrable_departure 0 t) ((X.spin_sq_integrable 0).mul_const _)
           intro ω
           dsimp only
           nlinarith [Real.one_sub_sq_div_two_le_cos (x := ω*t)]
      _ = 0 := by rw [integral_mul_const, hsq, zero_mul]
  have he := le_antisymm hdep (X.departure_nonneg 0 t)
  rw [Y.departure_eq_neg_sum hf] at he
  simpa using he

theorem conserved (hf : Y.HasTransform X.S) (t : ℝ) : ∑' x, Y.C t x = Y.χ := by
  have h := Y.sum_change hf t
  simp only [change,tsum_div_const] at h
  rw [(Y.summable_abs t).of_abs.tsum_sub (Y.summable_abs 0).of_abs] at h
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right Y.χ_pos.ne')

/-- Conservation supplies the constant term of the positive fractional kernel. -/
theorem departure_eq_sum (hf : Y.HasTransform X.S) (k t : ℝ) :
    X.departure k t = ∑' x : ℤ, Y.change t x * (1 - Real.cos (k*x)) := by
  rw [Y.departure_eq_neg_sum hf]
  simp_rw [mul_sub, mul_one, mul_comm (Y.change t _) (Real.cos _)]
  rw [(Y.summable_change t).tsum_sub (Y.summable_cos_change k t), Y.sum_change hf, zero_sub]

/-- Spatial moments below order two are integrals of the nonnegative departure. -/
theorem moment_formula (hf : Y.HasTransform X.S) {p : ℝ} (hp : 0 < p) (hp2 : p < 2) (t : ℝ) :
    Transport.momentNormalizer p * Y.moment p t =
      ∫ k in Ioi 0, X.departure k t * Transport.weight p k := by
  simp_rw [Y.departure_eq_sum hf, ← tsum_mul_right, mul_assoc]
  let f (x : ℤ) (k : ℝ) := Y.change t x * ((1-Real.cos (k*x)) * Transport.weight p k)
  have hi (x : ℤ) : IntegrableOn (f x) (Ioi 0) :=
    (Transport.fractionalKernel_dilate hp hp2 x).1.const_mul _
  have hn (x : ℤ) : ∫ k in Ioi 0, ‖f x k‖ =
      |Y.change t x| * (|(x:ℝ)| ^ p * Transport.momentNormalizer p) := by
    have he (k : ℝ) : ‖f x k‖ = |Y.change t x| * ((1 - Real.cos (k*x)) * Transport.weight p k) := by
      unfold f
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg
        (sub_nonneg.mpr (Real.cos_le_one _)) (Transport.weight_nonneg _ _))]
    simp_rw [he]
    rw [integral_const_mul, (Transport.fractionalKernel_dilate hp hp2 x).2]
  have hs : Summable fun x : ℤ => ∫ k in Ioi 0, ‖f x k‖ :=
    ((Y.summable_moment t hp hp2.le).mul_right (Transport.momentNormalizer p)).congr
      (fun x => by rw [hn]; ring)
  change _ = ∫ k in Ioi 0, ∑' x : ℤ, f x k
  rw [← integral_tsum_of_summable_integral_norm hi hs, moment, ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [show f x = fun k => Y.change t x * ((1-Real.cos (k*x)) * Transport.weight p k) from rfl,
    integral_const_mul, (Transport.fractionalKernel_dilate hp hp2 x).2]
  ring

/-- The second moment is determined by the curvature of the thermal change. -/
theorem tendsto_second (hf : Y.HasTransform X.S) (t : ℝ) :
    Tendsto (fun k => X.departure k t / k^2) (𝓝[≠] 0) (𝓝 (Y.moment 2 t / 2)) := by
  have hpt : (fun k => X.departure k t / k^2)
      = fun k => ∑' x : ℤ, Y.change t x * ((1-Real.cos (k*x)) / k^2) := by
    funext k
    rw [Y.departure_eq_sum hf, ← tsum_div_const]
    exact tsum_congr fun x => by ring
  have h₂ : Y.moment 2 t / 2 = ∑' x : ℤ, Y.change t x * ((x:ℝ)^2 / 2) := by
    rw [moment, ← tsum_div_const]
    exact tsum_congr fun x => by rw [Real.rpow_two,sq_abs]; ring
  rw [hpt,h₂]
  have hs : Summable (fun x : ℤ => |(x:ℝ)|^2 * |Y.change t x| / 2) := by
    simpa only [rpow_two] using (Y.summable_moment t (p := 2) (by norm_num) le_rfl).div_const 2
  refine tendsto_tsum_of_dominated_convergence hs
    (fun x => (tendsto_one_sub_cos_div x).const_mul _) ?_
  refine Eventually.of_forall fun k x => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernel_nonneg _ _), sq_abs]
  have hk : (1-Real.cos (k*x)) / k^2 ≤ (x:ℝ)^2 / 2 := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp; positivity
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := k*x)]
  calc _ ≤ |Y.change t x| * ((x:ℝ)^2/2) := mul_le_mul_of_nonneg_left hk (abs_nonneg _)
    _ = _ := by ring

end Correlation
end Kpz.ThermalTransport
