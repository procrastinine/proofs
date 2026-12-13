module

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Squared projection of one complex unit vector

Projection onto a fixed a-dimensional subspace of complex dimension D
gives a beta variable with parameters a and D-a. The endpoint a=D
is deterministic. Positive moments control the longest projected
vector, while inverse moments control the shortest one. At a=1 only
an inverse tail estimate is available.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Square

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Ω → ℝ} {a D j p : ℕ} {u : ℝ}

/-- The dimension of the subspace is positive and can equal
the dimension of the ambient space. -/
structure BetaLaw (μ : Measure Ω) (Z : Ω → ℝ) (a D : ℕ) : Prop where
  positive : 0 < a
  size : a ≤ D
  measurable : Measurable Z
  full : a = D → ∀ᵐ x ∂μ, Z x = 1
  distribution : a < D → μ.map Z = betaMeasure a ((D:ℝ)-a)

namespace BetaLaw

private lemma shift (x b : ℝ) (hx : 0 < x) (hb : 0 < b) :
    beta (x+1) b = beta x b * (x/(x+b)) := by
  have hp := Real.Gamma_pos_of_pos (add_pos hx hb)
  unfold beta
  rw [show x+1+b = x+b+1 by ring,Real.Gamma_add_one hx.ne',
    Real.Gamma_add_one (add_pos hx hb).ne']
  field_simp

private lemma normalize (b : ℝ) (hb : 0 < b) : beta 1 b = 1/b := by
  have hp := Real.Gamma_pos_of_pos hb
  rw [beta,Real.Gamma_one,add_comm,Real.Gamma_add_one hb.ne']
  field_simp

private lemma pdf {x b r : ℝ} (hx : 0 < x) (hb : 0 < b) :
    (betaPDF x b r).toReal = betaPDFReal x b r := by
  apply ENNReal.toReal_ofReal
  by_cases hr : 0 < r ∧ r < 1
  · exact (betaPDFReal_pos hr.1 hr.2 hx hb).le
  simp [betaPDFReal,hr]

private lemma change_shape {x y b : ℝ} {f : ℝ → ℝ}
    (hx : 0 < x) (hy : 0 < y) (hb : 0 < b)
    (hf : ∀ t : ℝ, 0 < t → t^(x-1) * f t = t^(y-1)) :
    (∫ t, f t ∂betaMeasure x b) = beta y b / beta x b := by
  have hpdf (a : ℝ) : Measurable (betaPDF a b) :=
    (measurable_betaPDFReal a b).ennreal_ofReal
  have hfin (a : ℝ) : ∀ᵐ t ∂(volume : Measure ℝ), betaPDF a b t < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hg (t : ℝ) : (betaPDF x b t).toReal • f t =
      beta y b / beta x b * ((betaPDF y b t).toReal • (1:ℝ)) := by
    rw [smul_eq_mul,smul_eq_mul,mul_one,pdf hx hb,pdf hy hb]
    by_cases ht : 0 < t ∧ t < 1
    · rw [betaPDFReal,betaPDFReal,ite_eq_left ht,ite_eq_left ht,← hf t ht.1]
      have hx' := beta_pos hx hb
      have hy' := beta_pos hy hb
      field_simp
    simp [betaPDFReal,ht]
  have hi : IsProbabilityMeasure (betaMeasure y b) := isProbabilityMeasureBeta hy hb
  rw [betaMeasure,integral_withDensity_eq_integral_toReal_smul (hpdf x) (hfin x) f]
  simp_rw [hg]
  rw [integral_const_mul,← integral_withDensity_eq_integral_toReal_smul (hpdf y) (hfin y)
    (fun _ => (1:ℝ))]
  change _ * (∫ _ : ℝ, (1:ℝ) ∂betaMeasure y b) = _
  simp

private lemma bounded_first {b : ℝ} (hb : 1 ≤ b) (r : ℝ) :
    betaPDF 1 b r ≤ ENNReal.ofReal b := by
  have hp := zero_lt_one.trans_le hb
  apply ENNReal.ofReal_le_ofReal
  by_cases hr : 0 < r ∧ r < 1
  · rw [betaPDFReal,ite_eq_left hr,normalize _ hp,sub_self,Real.rpow_zero,mul_one,one_div_one_div]
    exact mul_le_of_le_one_right hp.le
      (Real.rpow_le_one (sub_nonneg.mpr hr.2.le) (by linarith only [hr.1]) (sub_nonneg.mpr hb))
  simpa [betaPDFReal,hr] using hp.le

omit [IsProbabilityMeasure μ] in
theorem tail (h : BetaLaw μ Z 1 D) (hu : 1 ≤ u) :
    μ {x | u < (Z x)⁻¹} ≤ ENNReal.ofReal (D/u) := by
  have hp := zero_lt_one.trans_le hu
  rcases h.size.eq_or_lt with he|hd
  · have hz : ∀ᵐ x ∂μ, x ∉ {x | u < (Z x)⁻¹} := by
      filter_upwards [h.full he] with x hx
      simpa [hx] using not_lt.mpr hu
    exact le_trans (show μ _ ≤ 0 by simpa only [mem_ofPred_eq,not_not] using (ae_iff.mp hz).le) bot_le
  have hd' : 1 ≤ (D:ℝ)-1 := by rw [le_sub_iff_add_le]; exact_mod_cast hd
  have hs : {x | u < (Z x)⁻¹} ⊆ Z ⁻¹' Ioo 0 (1/u) := by
    intro x hx
    change u < (Z x)⁻¹ at hx
    have hz := inv_pos.mp (hp.trans hx)
    exact ⟨hz,by rw [lt_div_iff₀ hp,mul_comm]; rw [← one_div,lt_div_iff₀ hz] at hx; exact hx⟩
  apply (measure_mono hs).trans
  rw [← Measure.map_apply h.measurable measurableSet_Ioo,h.distribution hd,Nat.cast_one,betaMeasure,
    withDensity_apply _ measurableSet_Ioo]
  refine (lintegral_mono (fun t => bounded_first hd' t)).trans ?_
  rw [setLIntegral_const,Real.volume_Ioo,sub_zero,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← div_eq_mul_one_div]
  gcongr
  linarith

private lemma down {x b : ℝ} (hx : 0 < x) (hb : 0 < b) (p : ℕ) :
    beta x b ≤ beta (x+p) b * ((x+b+p)/x)^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hg := beta_pos (show 0 < x+p by positivity) hb
    have hr : beta (x+p) b ≤ beta (x+(p+1)) b * ((x+b+(p+1))/x) := by
      rw [← add_assoc x (p:ℝ) 1,shift _ _ (by positivity) hb]
      field_simp
      nlinarith only [hx,hb,Nat.cast_nonneg (α:=ℝ) p]
    rw [Nat.cast_succ,pow_succ',← mul_assoc]
    apply ih.trans
    exact mul_le_mul hr (pow_le_pow_left₀ (by positivity) (by gcongr; linarith) p)
      (by positivity) (hg.le.trans hr)

omit [IsProbabilityMeasure μ] in
private lemma moment_ratio (h : BetaLaw μ Z a D) (hd : a < D)
    {f : ℝ → ℝ} (hm : Measurable f) {y : ℝ} (hy : 0 < y)
    (hf : ∀ t : ℝ, 0 < t → t^((a:ℝ)-1) * f t = t^(y-1)) :
    (∫ ω, f (Z ω) ∂μ) = beta y ((D:ℝ)-a) / beta a ((D:ℝ)-a) := by
  have ha : 0 < (a:ℝ) := by exact_mod_cast h.positive
  have hb : 0 < (D:ℝ)-a := sub_pos.mpr (by exact_mod_cast hd)
  rw [← integral_map h.measurable.aemeasurable hm.aestronglyMeasurable,h.distribution hd]
  exact change_shape ha hy hb hf

private lemma full_power (h : BetaLaw μ Z a D) (he : a = D) {f : ℝ → ℝ} (hf : f 1 = 1) :
    ∫ ω, f (Z ω) ∂μ = 1 := by
  have hi : ∀ᵐ ω ∂μ, f (Z ω) = 1 :=
    (h.full he).mono fun _ hw => (congrArg f hw).trans hf
  simpa using integral_congr_ae hi

theorem inverse_power (h : BetaLaw μ Z a D) (hp : p < a) :
    Integrable (fun ξ => ((Z ξ)⁻¹)^p) μ ∧
    (∫ ξ, ((Z ξ)⁻¹)^p ∂μ) ≤ ((D:ℝ)/(a-(p:ℝ)))^p := by
  have ha : 0 < (a:ℝ) := by exact_mod_cast h.positive
  have hx : 0 < (a:ℝ)-p := sub_pos.mpr (by exact_mod_cast hp)
  rcases h.size.eq_or_lt with he|hd
  · have hi := h.full_power he (f:=fun t => (t⁻¹)^p) (by simp)
    refine ⟨Integrable.of_integral_ne_zero (hi.trans_ne one_ne_zero),hi.trans_le ?_⟩
    apply one_le_pow₀
    rw [one_le_div hx,he]
    exact sub_le_self _ (by positivity)
  have hb : 0 < (D:ℝ)-a := sub_pos.mpr (by exact_mod_cast hd)
  have he := h.moment_ratio hd (f:=fun t => (t⁻¹)^p) (by fun_prop) hx (by
    intro t ht
    rw [inv_pow,← div_eq_mul_inv,← Real.rpow_sub_natCast ht.ne',
      show (a:ℝ)-1-p = a-p-1 by ring])
  have hp₀ := beta_pos ha hb
  refine ⟨Integrable.of_integral_ne_zero (he.trans_ne (div_pos (beta_pos hx hb) hp₀).ne'),
    he.trans_le ?_⟩
  rw [div_le_iff₀ hp₀,mul_comm]
  have hi := down hx hb p
  rw [sub_add_cancel,show (a:ℝ)-p+(D-a)+p = D by ring] at hi
  exact hi

theorem inverse (h : BetaLaw μ Z (j+1) D) (hj : 0 < j) :
    Integrable (fun ξ => (Z ξ)⁻¹) μ ∧ (∫ ξ, (Z ξ)⁻¹ ∂μ) ≤ (D:ℝ)/j := by
  simpa using h.inverse_power (show 1 < j+1 by omega)

private lemma up {x b : ℝ} (hx : 0 < x) (hb : 0 < b) (p : ℕ) :
    beta (x+p) b ≤ beta x b * ((x+p)/(x+b))^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.cast_succ,← add_assoc x (p:ℝ) 1,shift _ _ (by positivity) hb,pow_succ,
      ← mul_assoc]
    have h₀ := beta_pos hx hb
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · exact ih.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (by linarith) (by positivity)) p) h₀.le)
    apply div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)

private lemma preserving {b : ℝ} (hb : 0 < b) (p : ℕ) :
    beta 1 b * (p.factorial/(1+b+p)^p : ℝ) ≤ beta (1+p) b := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hp : 0 < (p.factorial:ℝ) := by positivity
    have hg := beta_pos zero_lt_one hb
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ,
      ← add_assoc (1:ℝ) (p:ℝ) 1,shift _ _ (by positivity) hb]
    have hs : ((p:ℝ)+1) / (1+b+(p+1)) ≤ (1+p)/(1+p+b) :=
      div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)
    apply le_trans _ (mul_le_mul ih hs (by positivity) (beta_pos (by positivity) hb).le)
    rw [mul_assoc,div_mul_div_comm]
    apply mul_le_mul_of_nonneg_left _ hg.le
    rw [mul_comm ((p:ℝ)+1)]
    gcongr
    linarith

omit [IsProbabilityMeasure μ] in
private lemma positive_ratio (h : BetaLaw μ Z a D) (hd : a < D) (p : ℕ) :
    (∫ ξ, Z ξ ^ p ∂μ) = beta (a+p:ℝ) ((D:ℝ)-a) / beta a ((D:ℝ)-a) := by
  have hp : 0 < (a:ℝ) := by exact_mod_cast h.positive
  exact h.moment_ratio hd (f:=fun x => x^p) (by fun_prop) (by positivity) (by
    intro t ht
    rw [show (a:ℝ)+p-1 = a-1+p by ring,Real.rpow_add ht,Real.rpow_natCast])

omit [IsProbabilityMeasure μ] in
theorem recurrence (h : BetaLaw μ Z a D) (p : ℕ) :
    ((D:ℝ)+p) * (∫ ξ, Z ξ ^ (p+1) ∂μ) = ((a:ℝ)+p) * ∫ ξ, Z ξ ^ p ∂μ := by
  rcases h.size.eq_or_lt with he|hd
  · rw [he]
    exact congrArg (_ * ·) (integral_congr_ae (h.full he |>.mono fun x hx => by simp [hx]))
  have hx : 0 < (a:ℝ) := by exact_mod_cast h.positive
  have hb : 0 < (D:ℝ)-a := sub_pos.mpr (by exact_mod_cast hd)
  have hp := beta_pos hx hb
  have hD : 0 < D := by omega
  have hs : 0 < (D:ℝ)+p := by positivity
  rw [h.positive_ratio hd,h.positive_ratio hd,Nat.cast_succ,
    ← add_assoc (a:ℝ) (p:ℝ) 1,shift _ _ (by positivity) hb,
    show (a:ℝ)+p+(D-a:ℝ) = D+p by ring]
  field_simp

theorem mean (h : BetaLaw μ Z a D) : (∫ x, Z x ∂μ) = (a:ℝ)/D := by
  have hd := h.positive.trans_le h.size
  rw [eq_div_iff (by positivity),mul_comm]
  simpa using h.recurrence 0

theorem square (h : BetaLaw μ Z a D) :
    (∫ x, Z x ^ 2 ∂μ) = a*((a:ℝ)+1)/(D*((D:ℝ)+1)) := by
  have hd := h.positive.trans_le h.size
  have he := h.recurrence 1
  simp only [pow_one,Nat.cast_one,h.mean] at he
  rw [eq_div_iff (by positivity)]
  field_simp at he
  linarith only [he]

theorem moment (h : BetaLaw μ Z a D) (p : ℕ) :
    Integrable (fun ξ => (Z ξ)^p) μ ∧ (∫ ξ, (Z ξ)^p ∂μ) ≤ (((a:ℝ)+p)/D)^p := by
  have ha : 0 < (a:ℝ) := by exact_mod_cast h.positive
  rcases h.size.eq_or_lt with he|hd
  · have hi := h.full_power he (f:=fun t => t^p) (by simp)
    refine ⟨Integrable.of_integral_ne_zero (hi.trans_ne one_ne_zero),hi.trans_le ?_⟩
    apply one_le_pow₀
    rw [← he,one_le_div ha]
    exact le_add_of_nonneg_right (by positivity)
  have hb : 0 < (D:ℝ)-a := sub_pos.mpr (by exact_mod_cast hd)
  have hp₀ := beta_pos ha hb
  have he := h.positive_ratio hd p
  refine ⟨Integrable.of_integral_ne_zero
    (he.trans_ne (div_pos (beta_pos (by positivity) hb) hp₀).ne'),he.trans_le ?_⟩
  rw [div_le_iff₀ hp₀,mul_comm]
  simpa using up ha hb p

theorem coordinate (h : BetaLaw μ Z 1 D) (p : ℕ) :
    ((p:ℝ)/(Real.exp 1*(D+p)))^p ≤ ∫ ξ, (Z ξ)^p ∂μ := by
  have hd' : 1 ≤ (D:ℝ) := by exact_mod_cast h.size
  have hd₀ := zero_lt_one.trans_le hd'
  have hp : (0:ℝ) < D+p := by positivity
  rcases h.size.eq_or_lt with he|hd
  · rw [h.full_power he (f:=fun t => t^p) (by simp)]
    apply pow_le_one₀ (by positivity)
    rw [div_le_one (by positivity)]
    exact le_trans (le_add_of_nonneg_left hd₀.le)
      (le_mul_of_one_le_left hp.le (Real.one_le_exp (by norm_num)))
  have hb : 0 < (D:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hd)
  have hc := beta_pos zero_lt_one hb
  rw [h.positive_ratio hd p,Nat.cast_one,le_div_iff₀ hc,mul_comm,div_pow,mul_pow]
  have hi := preserving hb p
  rw [add_sub_cancel] at hi
  apply le_trans _ hi
  apply mul_le_mul_of_nonneg_left _ hc.le
  have hh := Real.pow_div_factorial_le_exp (x:=(p:ℝ)) (by positivity) p
  rw [div_le_iff₀ (by positivity),show Real.exp p = Real.exp 1 ^ p by simp] at hh
  rw [← div_div,div_le_div_iff_of_pos_right (by positivity),div_le_iff₀ (by positivity)]
  exact hh.trans_eq (mul_comm _ _)

end BetaLaw

end Kpz.Profile.UniformColour.Certificate.Square
