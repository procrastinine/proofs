import Kpz.Profile.ScatterRational

/-!
# Variation of a bounded rational function by horizontal crossings

For a monotone partition, integrate the number of open intervals
between consecutive function values that contain a given level.
Each such crossing gives a distinct root of the level polynomial.
When the level polynomial is identically zero there are no crossings.
-/

noncomputable section

open Set MeasureTheory Polynomial
open scoped ENNReal

namespace Kpz.Profile.Scatter

variable {n : ℕ} {f : ℝ → ℝ}

lemma PolyBound.continuous {g : ℝ → ℂ} (h : PolyBound n g) : Continuous g := by
  obtain ⟨p, _, he⟩ := h
  rw [← funext he]
  exact p.continuous.comp Complex.continuous_ofReal

lemma RatioBound.continuous {g : ℝ → ℂ} (h : RatioBound n g) : Continuous g := by
  obtain ⟨a, b, ha, hb, hn, he⟩ := h
  have hg : g = fun t => a t / b t := by
    funext t
    rw [he, mul_div_cancel_left₀ _ (hn t)]
  rw [hg]
  exact ha.continuous.div hb.continuous hn

lemma RatioBound.continuous_real (h : RatioBound n (fun t => (f t : ℂ))) : Continuous f :=
  Complex.continuous_re.comp h.continuous

private lemma cross_root {a b y : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (hy : y ∈ Ioo (min (f a) (f b)) (max (f a) (f b))) :
    ∃ t, t ∈ Ioo a b ∧ f t = y := by
  rcases le_total (f a) (f b) with h | h
  · rw [min_eq_left h, max_eq_right h] at hy
    exact intermediate_value_Ioo hab hf.continuousOn hy
  · rw [min_eq_right h, max_eq_left h] at hy
    exact intermediate_value_Ioo' hab hf.continuousOn hy

private def band (f : ℝ → ℝ) (x : ℕ → ℝ) (i : ℕ) : Set ℝ :=
  Ioo (min (f (x i)) (f (x (i + 1)))) (max (f (x i)) (f (x (i + 1))))

open Classical in
private lemma crossings (h : RatioBound n (fun t => (f t : ℂ))) {x : ℕ → ℝ}
    (hx : Monotone x) (k : ℕ) (y : ℝ) :
    ((Finset.range k).filter fun i => y ∈ band f x i).card ≤ n := by
  let S := (Finset.range k).filter fun i => y ∈ band f x i
  have hy (i : S) : y ∈ band f x i := (Finset.mem_filter.mp i.property).2
  choose t ht hf using fun i : S =>
    cross_root (hx (Nat.le_succ (i : ℕ))) h.continuous_real (hy i)
  have hmono : StrictMono t := by
    intro i j hij
    exact (ht i).2.trans_le ((hx (Nat.succ_le_of_lt hij)).trans (ht j).1.le)
  have hi : Function.Injective (fun i : S => (t i : ℂ)) :=
    Complex.ofReal_injective.comp hmono.injective
  obtain ⟨a, b, ha, hb, hn, he⟩ := h
  obtain ⟨p, hp, heval⟩ := ha.sub (hb.const_mul (y : ℂ))
  dsimp only at heval he
  have hz (i : S) : p.eval (t i : ℂ) = 0 := by
    rw [heval, he, hf, mul_comm, sub_self]
  by_contra! hgt
  have hcard : n < Fintype.card S := by simpa [S] using hgt
  have hpz := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hi hz
    (hp.trans_lt hcard)
  have hc (r : ℝ) : f r = y := by
    apply Complex.ofReal_injective
    apply mul_left_cancel₀ (hn r)
    have hr := heval r
    rw [hpz, eval_zero, he, eq_comm, sub_eq_zero, mul_comm (y : ℂ)] at hr
    exact hr
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hcard)
  have := hy i
  simp [band, hc] at this

/-- A direct estimate on every finite partition. -/
theorem RatioBound.sum_variation (h : RatioBound n (fun t => (f t : ℂ)))
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ t, |f t| ≤ M) {x : ℕ → ℝ} (hx : Monotone x) (k : ℕ) :
    (∑ i ∈ Finset.range k, |f (x (i + 1)) - f (x i)|) ≤ 2 * M * n := by
  classical
  let F (i : ℕ) := (band f x i).indicator (fun _ => (1 : ℝ))
  have h₁ (i : ℕ) : Integrable (F i) := by
    unfold F band
    exact (integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
  have he (i : ℕ) : (∫ y, F i y) = |f (x (i + 1)) - f (x i)| := by
    unfold F band
    rw [integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Ioo, smul_eq_mul, mul_one,
      max_sub_min_eq_abs, max_eq_left (abs_nonneg _)]
  have h₂ : Integrable ((Icc (-M) M).indicator fun _ => (n : ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have hbound (y : ℝ) : (∑ i ∈ Finset.range k, F i y) ≤
      (Icc (-M) M).indicator (fun _ => (n : ℝ)) y := by
    by_cases hy : y ∈ Icc (-M) M
    · rw [indicator_of_mem hy]
      simp only [F, Set.indicator, Finset.sum_boole]
      exact_mod_cast crossings h hx k y
    · rw [indicator_of_notMem hy]
      refine le_of_eq (Finset.sum_eq_zero fun i _ => indicator_of_notMem ?_ _)
      intro hmem
      apply hy
      obtain ⟨hlo, hhi⟩ := hmem
      exact ⟨(le_min (abs_le.mp (hb _)).1 (abs_le.mp (hb _)).1).trans hlo.le,
        hhi.le.trans (max_le (abs_le.mp (hb _)).2 (abs_le.mp (hb _)).2)⟩
  simp_rw [← he]
  rw [← integral_finsetSum _ (fun i _ => h₁ i)]
  refine (integral_mono (integrable_finsetSum _ (fun i _ => h₁ i)) h₂ hbound).trans_eq ?_
  rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc,
    max_eq_left (by linarith : 0 ≤ M - -M), smul_eq_mul]
  ring

/-- Total variation on the real Cayley chart. -/
theorem RatioBound.variation (h : RatioBound n (fun t => (f t : ℂ)))
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ t, |f t| ≤ M) :
    eVariationOn f Set.univ ≤ ENNReal.ofReal (2 * M * n) := by
  apply iSup_le
  rintro ⟨k, x, hx, -⟩
  simp only [edist_dist, Real.dist_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (h.sum_variation hM hb hx k)

end Kpz.Profile.Scatter
