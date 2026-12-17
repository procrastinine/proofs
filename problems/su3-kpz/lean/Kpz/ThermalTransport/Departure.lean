import Kpz.ThermalTransport.Frequency

/-!
# A pointwise-in-time estimate for the change in a thermal spin wave

The difference between the static and dynamical spin correlations has
a positive Fourier kernel. A moment just above the frequency transition
bounds that difference from above. For the lower estimate, retain only
frequencies of size at most the inverse observation time. This argument
does not use a time average.
-/

noncomputable section

open Filter Real MeasureTheory Set
open scoped Topology

namespace Kpz.ThermalTransport

theorem one_sub_cos_le_rpow {q : ℝ} (hq : 0 < q) (hq' : q ≤ 2) (x : ℝ) :
    1 - cos x ≤ 2 * |x|^q := by
  rcases le_total |x| 1 with hx | hx
  · have hh := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg x) hx hq.le hq'
    rw [Real.rpow_two, sq_abs] at hh
    linarith [Real.one_sub_sq_div_two_le_cos (x := x),sq_nonneg x]
  have hh := Real.one_le_rpow hx hq.le
  linarith [Real.neg_one_le_cos x]

namespace Spectrum

variable (X : Spectrum)

/-- $B(k,t)$ in the proof of un:thm:test. At momentum $k$ the baseline is
the total mass of the corresponding spin spectrum. -/
def departure (k t : ℝ) := ∫ ω : ℝ, 1 - Real.cos (ω*t) ∂X.S k

theorem integrable_cos (k t : ℝ) :
    Integrable (fun ω : ℝ => Real.cos (ω*t)) (X.S k) :=
  (integrable_const (1:ℝ)).mono' (by fun_prop) (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _)

theorem integrable_departure (k t : ℝ) :
    Integrable (fun ω : ℝ => 1 - Real.cos (ω*t)) (X.S k) :=
  (integrable_const _).sub (X.integrable_cos k t)

theorem departure_nonneg (k t : ℝ) : 0 ≤ X.departure k t :=
  integral_nonneg (fun _ => sub_nonneg.mpr (Real.cos_le_one _))

theorem departure_le_mass (k t : ℝ) : X.departure k t ≤ (X.S k).real univ * 2 := by
  refine (integral_mono (X.integrable_departure k t) (integrable_const (2:ℝ)) ?_).trans_eq ?_
  · intro ω
    change 1 - cos (ω*t) ≤ 2
    linarith [Real.neg_one_le_cos (ω*t)]
  · rw [integral_const,smul_eq_mul]

theorem departure_le_freqMoment (hA : UpperArc X.currentMass) {q : ℝ}
    (hq : 0 < q) (hq' : q ≤ 2) (k : ℝ) {t : ℝ} (ht : 0 < t) :
    X.departure k t ≤ 2 * t^q * Transport.freqMoment (X.S k) q := by
  have hqk := X.spin_integrable hA hq k
  have hb (ω : ℝ) : 1 - cos (ω*t) ≤ 2 * t^q * |ω|^q := by
    refine (one_sub_cos_le_rpow hq hq' _).trans_eq ?_
    rw [abs_mul, abs_of_pos ht, Real.mul_rpow (abs_nonneg _) ht.le]
    ring
  exact (integral_mono (X.integrable_departure k t) (hqk.const_mul (2 * t^q)) hb).trans_eq
    (integral_const_mul _ _)

/-- The estimate at all momenta uses only the upper current bound. -/
theorem departure_upper (hA : UpperArc X.currentMass) {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → ∀ k,
      X.departure k t ≤ C * min ((t^(2/3+δ) * k)^2) 2 := by
  let q := 4/3 + min (2*δ) (1/3)
  have hq : 4/3 < q := lt_add_of_pos_right _ (by positivity)
  have hq' : q ≤ 2 := by dsimp [q]; linarith [min_le_right (2*δ) (1/3)]
  have hq'' : q ≤ (2/3+δ)*2 := by dsimp [q]; linarith [min_le_left (2*δ) (1/3)]
  obtain ⟨C,hC,hU⟩ := X.spin_above_critical hA hq
  obtain ⟨B,hB⟩ := X.spinBound
  let M := max (2*C) B
  have hM : 0 < M := (show 0 < 2*C by positivity).trans_le (le_max_left ..)
  refine ⟨M,hM,fun t ht k => ?_⟩
  have ht' := zero_lt_one.trans_le ht
  rw [mul_min_of_nonneg _ _ hM.le]
  refine le_min ?_ ((X.departure_le_mass k t).trans
    (mul_le_mul_of_nonneg_right ((hB k).trans (le_max_right ..)) (by norm_num)))
  have hs : t^q ≤ (t^(2/3+δ))^2 := by
    rw [← Real.rpow_two, ← Real.rpow_mul ht'.le]
    exact rpow_le_rpow_of_exponent_le ht hq''
  calc _ ≤ 2 * t^q * Transport.freqMoment (X.S k) q :=
        X.departure_le_freqMoment hA (by linarith) hq' _ ht'
    _ ≤ 2 * t^q * (C*k^2) := mul_le_mul_of_nonneg_left (hU _) (by positivity)
    _ = 2*C * (t^q * k^2) := by ring
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul (le_max_left ..) (mul_le_mul_of_nonneg_right hs (sq_nonneg _))
        (by positivity) hM.le

/-- Restriction to the small-frequency interval. -/
theorem departure_lower_at_cut (k : ℝ) {t : ℝ} (ht : 0 < t) :
    43 / 96 * t^2 * ((Dk k)^2 * X.currentMass k t⁻¹) ≤ X.departure k t := by
  let B := Icc (-t⁻¹) t⁻¹
  have hm : MeasurableSet B := measurableSet_Icc
  have hb (ω : ℝ) (hw : ω ∈ B) : 43 / 96 * t^2 * ω^2 ≤ 1 - cos (ω*t) := by
    have hω : |ω| ≤ t⁻¹ := abs_le.mpr hw
    have h : |ω*t| ≤ 1 := by
      rw [abs_mul, abs_of_pos ht]
      exact (mul_le_mul_of_nonneg_right hω ht.le).trans_eq (inv_mul_cancel₀ ht.ne')
    exact (show (43:ℝ)/96*t^2*ω^2 = 43/96*(ω*t)^2 by ring).trans_le (one_sub_cos_ge h)
  have hi := X.integrable_departure k t
  calc _ = ∫ ω in B, 43 / 96 * t^2 * ω^2 ∂X.S k := by
            rw [integral_const_mul, setIntegral_sq_of_ward (X.ward k) _ hm]
            rfl
    _ ≤ ∫ ω in B, 1 - Real.cos (ω*t) ∂X.S k :=
      setIntegral_mono_on ((X.spin_sq_integrable k).const_mul _).integrableOn hi.integrableOn hm hb
    _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ fun _ => sub_nonneg.mpr (Real.cos_le_one _))

/-- The lower estimate uses only the lower current bound. The coefficient
of $t^2 k^2$ can be chosen equal to the half-width of the momentum band. -/
theorem departure_lower (hA : LowerArc X.currentMass) {δ : ℝ} (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ t : ℝ in atTop, ∀ k, |k| ≤ c*t^(-(2/3+δ)) →
      c*t^(-(2/3+δ)) * t^2 * k^2 ≤ X.departure k t := by
  obtain ⟨b,w₀,hb,h₀,hL⟩ := hA (δ/2) (by linarith)
  rw [show 2/3+2*(δ/2)=2/3+δ by ring] at hL
  let c := min 1 (43*b/384)
  have hc : 0 < c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := min_le_left ..
  have hcb : c ≤ 43*b/384 := min_le_right ..
  refine ⟨c,hc,hc1,?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop w₀⁻¹] with t ht ht₀
  have ht' := zero_lt_one.trans_le ht
  have ht1 : t⁻¹ ≤ w₀ := (inv_le_comm₀ ht' h₀).mpr ht₀
  intro k hk
  have hk1 : |k| ≤ 1 := hk.trans ((mul_le_of_le_one_right hc.le
    (rpow_le_one_of_one_le_of_nonpos ht (by linarith))).trans hc1)
  have hkw : |k| ≤ b*t^(-(2/3+δ)) :=
    hk.trans (mul_le_mul_of_nonneg_right (by linarith : c ≤ b) (by positivity))
  have hkw' : |k| ≤ b*t⁻¹^(2/3+δ) := by
    rwa [Real.inv_rpow ht'.le, ← Real.rpow_neg ht'.le]
  have hL' := hL k t⁻¹ (by positivity) ht1 hkw'
  rw [Real.inv_rpow ht'.le, ← Real.rpow_neg ht'.le] at hL'
  calc
    _ ≤ 43*b/384*t^(-(2/3+δ)) * t^2 * k^2 := by gcongr
    _ = 43/96 * t^2 * (k^2/4 * (b*t^(-(2/3+δ)))) := by ring
    _ ≤ 43/96 * t^2 * ((Dk k)^2 * X.currentMass k t⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (gradient_lower hk1) hL'
        (by positivity) (sq_nonneg _)) (by positivity)
    _ ≤ _ := X.departure_lower_at_cut k ht'

end Spectrum
end Kpz.ThermalTransport
