import Kpz.ThermalTransport.GaussMoment

/-!
# Spatial moments from Gaussian tests of the two-point function

The Gaussian average of the departure over the momentum is a sum of the
two-point function against a Gaussian in space. The limit of these sums with
a uniform rate, together with the upper bound on the current spectrum, gives
the limit of every spatial moment of order between zero and two.
-/

noncomputable section

open Filter Real MeasureTheory Set
open scoped Topology
open Kpz.Transport (weight weight_nonneg momentNormalizer momentNormalizer_pos)

namespace Kpz.ThermalTransport

/-- The Fourier transform of a real Gaussian. -/
lemma gauss_fourier (x : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ∫ p : ℝ, Complex.exp (Complex.I*x*p)*Complex.exp (-((μ^2:ℝ):ℂ)*(p:ℂ)^2) =
      ((√π/μ*exp (-(x/(2*μ))^2):ℝ):ℂ) := by
  have hb : 0 < ((μ^2:ℝ):ℂ).re := by rw [Complex.ofReal_re]; positivity
  have e₁ : ((π:ℂ)/((μ^2:ℝ):ℂ))^(1/2:ℂ) = ((√π/μ:ℝ):ℂ) := by
    rw [← Complex.ofReal_div,show (1/2:ℂ) = ((1/2:ℝ):ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity),← Real.sqrt_eq_rpow,Real.sqrt_div pi_pos.le,
      Real.sqrt_sq hμ.le]
  have e₂ : Complex.exp (-(x:ℂ)^2/(4*((μ^2:ℝ):ℂ))) = ((exp (-(x/(2*μ))^2):ℝ):ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    have : (μ:ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
    field_simp
    ring
  rw [fourierIntegral_gaussian hb (x:ℂ),e₁,e₂,← Complex.ofReal_mul]

/-- The Gaussian average of a wave. -/
lemma gaussMean_cos (x : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    gaussMean (fun p => cos (p*x)) μ = exp (-(x/(2*μ))^2) := by
  have h₁ : ∫ p : ℝ, cos (p*x)*exp (-(μ*p)^2) =
      (∫ p : ℝ, Complex.exp (Complex.I*x*p)*Complex.exp (-((μ^2:ℝ):ℂ)*(p:ℂ)^2)).re := by
    have hi : Integrable fun p : ℝ => Complex.exp (Complex.I*x*p)*
        Complex.exp (-((μ^2:ℝ):ℂ)*(p:ℂ)^2) := by
      refine (integrable_exp_neg_mul_sq (b := μ^2) (by positivity)).mono'
        (by fun_prop) (ae_of_all _ fun p => le_of_eq ?_)
      rw [norm_mul,Complex.norm_exp,Complex.norm_exp]
      have e₁ : (Complex.I*x*p).re = 0 := by simp
      have e₂ : (-((μ^2:ℝ):ℂ)*(p:ℂ)^2).re = -μ^2*p^2 := by
        rw [← Complex.ofReal_pow,← Complex.ofReal_neg,← Complex.ofReal_mul,Complex.ofReal_re]
      rw [e₁,e₂,exp_zero,one_mul]
    refine Eq.trans ?_ (Complex.reCLM.integral_comp_comm hi)
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have e₂ : Complex.exp (-((μ^2:ℝ):ℂ)*(p:ℂ)^2) = ((exp (-(μ*p)^2):ℝ):ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have e₁ : Complex.exp (Complex.I*x*p) = Complex.exp ((p*x:ℝ)*Complex.I) := by
      congr 1; push_cast; ring
    change _ = (Complex.exp (Complex.I*x*p)*Complex.exp (-((μ^2:ℝ):ℂ)*(p:ℂ)^2)).re
    rw [e₂,e₁,Complex.re_mul_ofReal,Complex.exp_ofReal_mul_I_re]
  have h₃ := integral_comp_abs (f := fun p => cos (p*x)*exp (-(μ*p)^2))
  have h₄ : (∫ p : ℝ, cos (|p| * x)*exp (-(μ*|p|)^2)) = ∫ p : ℝ, cos (p*x)*exp (-(μ*p)^2) := by
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only
    rw [mul_pow,sq_abs,← mul_pow]
    rcases abs_choice p with h₅ | h₅ <;> rw [h₅]
    rw [neg_mul,cos_neg]
  rw [h₄,h₁,gauss_fourier x hμ,Complex.ofReal_re] at h₃
  have h₅ : √π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
  unfold gaussMean
  rw [show 2*μ/√π*(∫ p in Ioi 0, cos (p*x)*exp (-(μ*p)^2)) =
    μ/√π*(2*∫ p in Ioi 0, cos (p*x)*exp (-(μ*p)^2)) by ring,← h₃]
  field_simp

namespace Correlation
variable (Y : Correlation) {X : Spectrum}

/-- The Gaussian average of the departure. -/
theorem gaussMean_departure (hf : Y.HasTransform X.S) (t : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    gaussMean (fun k => X.departure k t) μ =
      -∑' x : ℤ, Y.change t x*exp (-((x:ℝ)/(2*μ))^2) := by
  have hs := (Y.summable_change t).abs
  obtain ⟨F,hF⟩ : ∃ F : ℤ → ℝ → ℝ, F = fun x k =>
      Y.change t x*(cos (k*x)*exp (-(μ*k)^2)) := ⟨_,rfl⟩
  have hFi (x : ℤ) : IntegrableOn (F x) (Ioi 0) := by
    rw [hF]
    exact (gauss_mul (m := fun k => cos (k*x)) (by fun_prop) (A := 1)
      (fun k => abs_cos_le_one _) hμ).const_mul _
  obtain ⟨I,hI⟩ : ∃ I, I = ∫ k in Ioi (0:ℝ), exp (-(μ*k)^2) := ⟨_,rfl⟩
  have hFn (x : ℤ) : ∫ k in Ioi 0, ‖F x k‖ ≤ |Y.change t x| * I := by
    rw [hI,← integral_const_mul]
    refine integral_mono (hFi x).norm ((gauss_weight hμ).const_mul _) fun k => ?_
    rw [hF]
    simp only [Real.norm_eq_abs,abs_mul,abs_exp]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (exp_pos _).le (abs_cos_le_one _))
      (abs_nonneg _)
  have h₁ := integral_tsum_of_summable_integral_norm hFi
    (Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hFn
      (hs.mul_right I))
  have h₂ (x : ℤ) : 2*μ/√π*∫ k in Ioi 0, F x k = Y.change t x*exp (-((x:ℝ)/(2*μ))^2) := by
    rw [hF,integral_const_mul,← gaussMean_cos x hμ]
    unfold gaussMean
    ring
  have h₃ (k : ℝ) : X.departure k t*exp (-(μ*k)^2) = -∑' x : ℤ, F x k := by
    rw [Y.departure_eq_neg_sum hf,neg_mul,← tsum_mul_right]
    congr 1
    refine tsum_congr fun x => ?_
    rw [hF]; ring
  unfold gaussMean
  simp only [h₃]
  rw [integral_neg,← h₁,mul_neg,← tsum_mul_left]
  exact congrArg Neg.neg (tsum_congr h₂)

/-- The sum of the two-point function against a Gaussian in space of width `μ`. -/
def gaussSum (t μ : ℝ) : ℝ := ∑' x : ℤ, exp (-((x:ℝ)/(2*μ))^2)*Y.C t x

lemma summable_gauss (t μ : ℝ) : Summable fun x : ℤ => exp (-((x:ℝ)/(2*μ))^2)*Y.C t x :=
  Summable.of_norm_bounded (Y.summable_abs t) fun x => by
    rw [Real.norm_eq_abs,abs_mul,abs_exp]
    exact mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))

/-- At time zero a wide Gaussian sum differs little from the susceptibility. -/
lemma gaussSum_zero : ∃ D : ℝ, 0 ≤ D ∧ ∀ μ : ℝ, 0 < μ → |Y.gaussSum 0 μ - Y.χ| ≤ D/μ^2 := by
  refine ⟨∑' x : ℤ, (1+(x:ℝ)^2)*|Y.C 0 x|,tsum_nonneg fun x => by positivity,fun μ hμ => ?_⟩
  unfold gaussSum χ
  rw [← (Y.summable_gauss 0 μ).tsum_sub (Y.summable_abs 0).of_abs,← tsum_div_const]
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded ((Y.summable 0).div_const _).hasSum fun x => ?_
  have h₁ := add_one_le_exp (-((x:ℝ)/(2*μ))^2)
  have h₂ : exp (-((x:ℝ)/(2*μ))^2) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  rw [show exp (-((x:ℝ)/(2*μ))^2)*Y.C 0 x - Y.C 0 x = (exp (-((x:ℝ)/(2*μ))^2)-1)*Y.C 0 x by ring,
    Real.norm_eq_abs,abs_mul,abs_of_nonpos (by linarith),mul_div_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [le_div_iff₀ (by positivity)]
  have h₃ : ((x:ℝ)/(2*μ))^2*μ^2 = (x:ℝ)^2/4 := by field_simp; norm_num
  have h₄ : -(exp (-((x:ℝ)/(2*μ))^2)-1)*μ^2 ≤ ((x:ℝ)/(2*μ))^2*μ^2 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  nlinarith [sq_nonneg (x:ℝ)]

lemma gaussMean_sum (hf : Y.HasTransform X.S) (t : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    gaussMean (fun k => X.departure k t) μ = (Y.gaussSum 0 μ - Y.gaussSum t μ)/Y.χ := by
  rw [Y.gaussMean_departure hf t hμ]
  unfold gaussSum
  rw [← (Y.summable_gauss 0 μ).tsum_sub (Y.summable_gauss t μ),← tsum_div_const,← tsum_neg]
  refine tsum_congr fun x => ?_
  unfold change
  ring

lemma weight_dilate {a : ℝ} (ha : 0 < a) (ℓ : ℝ) (f : ℝ → ℝ) :
    ∫ p in Ioi 0, f (p/a)*weight ℓ p = a^(-ℓ)*∫ p in Ioi 0, f p*weight ℓ p := by
  have h := integral_comp_mul_left_Ioi (fun p => f p*weight ℓ (a*p)) 0 (inv_pos.mpr ha)
  rw [mul_zero,inv_inv,smul_eq_mul] at h
  have h₁ (p : ℝ) : f (p/a)*weight ℓ p = f (a⁻¹*p)*weight ℓ (a*(a⁻¹*p)) := by
    rw [mul_inv_cancel_left₀ ha.ne',inv_mul_eq_div]
  have h₂ (p : ℝ) : f p*weight ℓ (a*p) = a^(-1-ℓ)*(f p*weight ℓ p) := by
    unfold weight
    rw [abs_mul,abs_of_pos ha,Real.mul_rpow ha.le (abs_nonneg _)]
    ring
  simp only [h₁]
  rw [h]
  simp only [h₂]
  rw [integral_const_mul,← mul_assoc]
  congr 1
  rw [mul_comm,← Real.rpow_add_one ha.ne']
  congr 1
  ring

/-- **The limit of the spatial moments.** The function `M` is the limiting departure at the
momentum `p t^{-2/3}`. It is enough to know the limit of the Gaussian sums, with a power of `t` as
the rate for all widths above `t^{2/3}`. -/
theorem moment_limit (hf : Y.HasTransform X.S) (hA : UpperArc X.currentMass) {M : ℝ → ℝ}
    (hM : Measurable M) (hM₀ : ∀ p, 0 ≤ M p) {A B η : ℝ} (hη : 0 < η) (hMA : ∀ p, M p ≤ A)
    (hMq : ∀ p, M p ≤ A*p^2)
    (hl : ∀ s : ℝ, 0 < s → Tendsto (fun t : ℝ => Y.gaussSum t (t^(2/3:ℝ)*s)) atTop
      (𝓝 (Y.χ*(1-gaussMean M s))))
    (hr : ∀ᶠ t : ℝ in atTop, ∀ s : ℝ, 1 ≤ s →
      |Y.gaussSum t (t^(2/3:ℝ)*s) - Y.χ*(1-gaussMean M s)| ≤ B*t^(-η))
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 2) :
    Tendsto (fun t => Y.moment ℓ t/t^(2*ℓ/3)) atTop
      (𝓝 ((∫ p in Ioi 0, M p*weight ℓ p)/momentNormalizer ℓ)) := by
  obtain ⟨m,hm⟩ := X.spinBound
  obtain ⟨D,hD,hz⟩ := Y.gaussSum_zero
  have hχ := Y.χ_pos
  have hn := momentNormalizer_pos hℓ hℓ'
  obtain ⟨f,hf'⟩ : ∃ f : ℝ → ℝ → ℝ, f = fun t p => X.departure (p/t^(2/3:ℝ)) t := ⟨_,rfl⟩
  have hB₀ : 0 ≤ B := by
    obtain ⟨t,ht,ht₀⟩ := (hr.and (eventually_gt_atTop 0)).exists
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (ht 1 le_rfl))
      (Real.rpow_pos_of_pos ht₀ _)
  -- the Gaussian average of the departure
  have hg (t s : ℝ) (ht : 0 < t) (hs : 0 < s) : gaussMean (f t) s - gaussMean M s =
      ((Y.gaussSum 0 (t^(2/3:ℝ)*s) - Y.χ) -
        (Y.gaussSum t (t^(2/3:ℝ)*s) - Y.χ*(1-gaussMean M s)))/Y.χ := by
    have ha : 0 < t^(2/3:ℝ) := Real.rpow_pos_of_pos ht _
    rw [hf']
    simp only
    rw [gaussMean_scale (fun k => X.departure k t) ha,Y.gaussMean_sum hf t (by positivity)]
    field_simp
    ring
  obtain ⟨κ,hκ⟩ : ∃ κ, κ = min η (4/3) := ⟨_,rfl⟩
  have hκ₀ : 0 < κ := by rw [hκ]; exact lt_min hη (by norm_num)
  have hwide (t s : ℝ) (ht : 1 ≤ t) (hs : 1 ≤ s) :
      |Y.gaussSum 0 (t^(2/3:ℝ)*s) - Y.χ| ≤ D*t^(-κ) := by
    have ht₀ : 0 < t := by linarith
    have ha : 0 < t^(2/3:ℝ) := Real.rpow_pos_of_pos ht₀ _
    refine (hz _ (by positivity)).trans ?_
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hD
    calc ((t^(2/3:ℝ)*s)^2)⁻¹ ≤ ((t^(2/3:ℝ))^2)⁻¹ := by
          refine inv_anti₀ (by positivity) (pow_le_pow_left₀ ha.le (le_mul_of_one_le_right ha.le hs) 2)
      _ = t^(-(4/3):ℝ) := by
          rw [← Real.rpow_two,← Real.rpow_mul ht₀.le,← Real.rpow_neg ht₀.le]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le ht (by
          rw [hκ]; exact neg_le_neg (min_le_right _ _))
  have hmain := fractional_limit (f := f) (M := M) (A := max A (2*m)) (B := (D+B)/Y.χ) (η := κ)
    (fun t => by
      rw [hf']; exact (Y.continuous_departure hf t).measurable.comp (measurable_id.div_const _))
    (fun t p => by rw [hf']; exact X.departure_nonneg _ _) hM hM₀ hκ₀
    (Eventually.of_forall fun t p => by
      rw [hf']
      refine (X.departure_le_mass _ t).trans (le_trans ?_ (le_max_right _ _))
      linarith [hm (p/t^(2/3:ℝ))])
    (fun p => (hMA p).trans (le_max_left _ _))
    (fun p => (hMq p).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
    (fun ε hε => ?_) (fun s hs => ?_) ?_ hℓ hℓ'
  · refine (hmain.div_const _).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have ha : 0 < t^(2/3:ℝ) := Real.rpow_pos_of_pos ht _
    rw [hf']
    simp only
    rw [weight_dilate ha ℓ (fun k => X.departure k t),← Y.moment_formula hf hℓ hℓ',
      ← Real.rpow_mul ht.le,show 2/3*(-ℓ) = -(2*ℓ/3) by ring,Real.rpow_neg ht.le]
    field_simp
  · obtain ⟨C,hC,hU⟩ := X.departure_upper hA (show 0 < ε/2 by positivity)
    refine ⟨C,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht p
    have ht₀ : 0 < t := by linarith
    rw [hf']
    refine (hU t ht _).trans ((mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le).trans
      (le_of_eq ?_))
    rw [Real.rpow_add ht₀]
    have h₁ : t^(2/3:ℝ)*t^(ε/2)*(p/t^(2/3:ℝ)) = t^(ε/2)*p := by
      have : t^(2/3:ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht₀ _).ne'
      field_simp
    rw [h₁,mul_pow,← Real.rpow_two (t^(ε/2)),← Real.rpow_mul ht₀.le,div_mul_cancel₀ _ two_ne_zero]
    ring
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have h₁ : Tendsto (fun t : ℝ => (D/(t^(2/3:ℝ)*s)^2 +
        |Y.gaussSum t (t^(2/3:ℝ)*s) - Y.χ*(1-gaussMean M s)|)/Y.χ) atTop (𝓝 0) := by
      have h₂ : Tendsto (fun t : ℝ => (t^(2/3:ℝ)*s)^2) atTop atTop :=
        (tendsto_pow_atTop two_ne_zero).comp
          ((tendsto_rpow_atTop (by norm_num)).atTop_mul_const hs)
      have h₃ := (tendsto_iff_norm_sub_tendsto_zero.mp (hl s hs))
      have := ((h₂.const_div_atTop D).add h₃).div_const Y.χ
      simpa using this
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h₁
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have ha : 0 < t^(2/3:ℝ) := Real.rpow_pos_of_pos ht _
    rw [hg t s ht hs,Real.norm_eq_abs,abs_div,abs_of_pos hχ]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
      (add_le_add (hz _ (by positivity)) le_rfl)) hχ.le
  · filter_upwards [hr,eventually_ge_atTop (1:ℝ)] with t h₁ ht s hs
    rw [hg t s (by linarith) (by linarith),abs_div,abs_of_pos hχ,div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) hχ.le
    rw [add_mul]
    refine add_le_add (hwide t s ht hs) ((h₁ s hs).trans (mul_le_mul_of_nonneg_left ?_ hB₀))
    exact Real.rpow_le_rpow_of_exponent_le ht (by rw [hκ]; exact neg_le_neg (min_le_left _ _))

end Correlation
end Kpz.ThermalTransport
