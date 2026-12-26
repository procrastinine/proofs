import Kpz.Profile.WavePoisson

/-!
# A Poisson list with a small error

The mean squared distance between a phase and the product over a Poisson list is one minus a damped
cosine of the difference of the two phases. If the integrals of this quantity against two weights
are small, there is a list for which both weighted distances are small and whose length is at most
of the order of the intensity.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ComplexConjugate

namespace Kpz.Profile

variable {X : Type*} [MeasurableSpace X]

/-- The mean squared distance between a phase and the product over a Poisson list. -/
theorem poisson_distance (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν] {f : X → ℂ}
    (hf : Measurable f) (hu : ∀ x, ‖f x‖ = 1) (θ : ℝ) :
    (∫ s, ‖Complex.exp (θ*Complex.I) - sampleProduct f s‖^2/2 ∂sampleLaw r ν) =
      1 - exp (-poissonLoss r ν f)*cos (θ - poissonPhase r ν f) := by
  have hi : Integrable (sampleProduct f) (sampleLaw r ν) :=
    (integrable_const (1:ℝ)).mono' (measurable_sampleProduct hf).aestronglyMeasurable
      (.of_forall fun s => (norm_sampleProduct hu s).le)
  have he (s : Sample X) : ‖Complex.exp (θ*Complex.I) - sampleProduct f s‖^2/2 =
      1 - (Complex.exp ((-θ:ℝ)*Complex.I)*sampleProduct f s).re := by
    have h₁ : conj (sampleProduct f s)*Complex.exp (θ*Complex.I) =
        conj (Complex.exp ((-θ:ℝ)*Complex.I)*sampleProduct f s) := by
      rw [map_mul,← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,mul_comm]
      congr 2; push_cast; ring
    rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
      norm_sampleProduct hu,Complex.norm_exp_ofReal_mul_I,mul_comm (Complex.exp _),h₁,
      Complex.conj_re]
    ring
  simp_rw [he]
  have h₂ : Integrable (fun s => Complex.exp ((-θ:ℝ)*Complex.I)*sampleProduct f s)
      (sampleLaw r ν) := hi.const_mul _
  have h₃ : (∫ s, (Complex.exp ((-θ:ℝ)*Complex.I)*sampleProduct f s).re ∂sampleLaw r ν) =
      exp (-poissonLoss r ν f)*cos (θ - poissonPhase r ν f) := by
    have hre : (∫ s, (Complex.exp ((-θ:ℝ)*Complex.I)*sampleProduct f s).re ∂sampleLaw r ν) =
        (∫ s, Complex.exp ((-θ:ℝ)*Complex.I)*sampleProduct f s ∂sampleLaw r ν).re := integral_re h₂
    obtain ⟨z,hz⟩ : ∃ z, z = ∫ x, f x ∂ν := ⟨_,rfl⟩
    rw [hre,integral_const_mul,poisson_product r ν hf hu,← Complex.exp_add,Complex.exp_re,
      poissonLoss,poissonPhase,← hz]
    have e₁ : (((-θ:ℝ):ℂ)*Complex.I + (r:ℂ)*(z-1)).re = -((r:ℝ)*(1-z.re)) := by
      simp [Complex.mul_re]; ring
    have e₂ : (((-θ:ℝ):ℂ)*Complex.I + (r:ℂ)*(z-1)).im = -(θ-(r:ℝ)*z.im) := by
      simp [Complex.mul_im]; ring
    rw [e₁,e₂,cos_neg]
  have h₄ : Integrable (fun s => (Complex.exp ((-θ:ℝ)*Complex.I)*sampleProduct f s).re)
      (sampleLaw r ν) := h₂.re
  rw [integral_sub (integrable_const _) h₄,h₃,integral_const,probReal_univ,one_smul]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- The mean over the lists of a weighted distance. -/
lemma distance_mean (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν] {F : Ω → X → ℂ}
    (hF : Measurable (Function.uncurry F)) (hu : ∀ w x, ‖F w x‖ = 1) {θ W : Ω → ℝ}
    (hθ : Measurable θ) (hW : Measurable W) (hW₀ : ∀ w, 0 ≤ W w) (hW₁ : ∀ w, W w ≤ 1) :
    Integrable (fun s => ∫ w, W w*‖Complex.exp (θ w*Complex.I) - sampleProduct (F w) s‖^2 ∂μ)
      (sampleLaw r ν) ∧
    ∫ s, (∫ w, W w*‖Complex.exp (θ w*Complex.I) - sampleProduct (F w) s‖^2 ∂μ) ∂sampleLaw r ν =
      2*∫ w, W w*(1 - exp (-poissonLoss r ν (F w))*cos (θ w - poissonPhase r ν (F w))) ∂μ := by
  obtain ⟨f,hf⟩ : ∃ f : Sample X × Ω → ℝ, f = fun z =>
      W z.2*‖Complex.exp (θ z.2*Complex.I) - sampleProduct (F z.2) z.1‖^2 := ⟨_,rfl⟩
  have hm : Measurable f := by
    rw [hf]
    refine (hW.comp measurable_snd).mul (Measurable.pow_const (Measurable.norm ?_) 2)
    exact (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
      (hθ.comp measurable_snd)).mul_const _)).sub (joint_sampleProduct hF)
  have hb (z) : ‖f z‖ ≤ 4 := by
    have h₁ := norm_sub_le (Complex.exp (θ z.2*Complex.I)) (sampleProduct (F z.2) z.1)
    rw [Complex.norm_exp_ofReal_mul_I,norm_sampleProduct (hu z.2)] at h₁
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
    rw [hf,Real.norm_of_nonneg (mul_nonneg (hW₀ _) (sq_nonneg _))]
    calc _ ≤ 1*(1+1:ℝ)^2 := mul_le_mul (hW₁ _) h₂ (sq_nonneg _) zero_le_one
      _ = _ := by norm_num
  have hi : Integrable f ((sampleLaw r ν).prod μ) :=
    (integrable_const (4:ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ hb)
  have h₁ : (fun s => ∫ w, W w*‖Complex.exp (θ w*Complex.I) - sampleProduct (F w) s‖^2 ∂μ) =
      fun s => ∫ w, f (s,w) ∂μ := by rw [hf]
  rw [h₁]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [integral_integral_swap (f := fun s w => f (s,w)) hi,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only
  rw [← poisson_distance r ν (f := F w) (hF.comp measurable_prodMk_left) (hu w),hf]
  simp only
  rw [integral_const_mul,integral_div]
  ring

/-- **A good list.** If the mean distances for two weights are at most `a` and `b`, there is a list
for which the two distances are at most `3a` and `3b` and whose length is controlled by the
intensity. -/
theorem good_sample (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν] {F : Ω → X → ℂ}
    (hF : Measurable (Function.uncurry F)) (hu : ∀ w x, ‖F w x‖ = 1) {θ W V : Ω → ℝ}
    (hθ : Measurable θ) (hW : Measurable W) (hW₀ : ∀ w, 0 ≤ W w) (hW₁ : ∀ w, W w ≤ 1)
    (hV : Measurable V) (hV₀ : ∀ w, 0 ≤ V w) (hV₁ : ∀ w, V w ≤ 1) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (p : ℕ)
    (h₁ : 2*∫ w, W w*(1 - exp (-poissonLoss r ν (F w))*cos (θ w - poissonPhase r ν (F w))) ∂μ ≤ a)
    (h₂ : 2*∫ w, V w*(1 - exp (-poissonLoss r ν (F w))*cos (θ w - poissonPhase r ν (F w))) ∂μ ≤ b) :
    ∃ s : Sample X,
      ∫ w, W w*‖Complex.exp (θ w*Complex.I) - sampleProduct (F w) s‖^2 ∂μ ≤ 3*a ∧
      ∫ w, V w*‖Complex.exp (θ w*Complex.I) - sampleProduct (F w) s‖^2 ∂μ ≤ 3*b ∧
      (1+(s.1:ℝ))^p ≤ 3*(momentConstant p*(1+(r:ℝ))^p) := by
  obtain ⟨i₁,e₁⟩ := distance_mean (μ := μ) r ν hF hu hθ hW hW₀ hW₁
  obtain ⟨i₂,e₂⟩ := distance_mean (μ := μ) r ν hF hu hθ hV hV₀ hV₁
  obtain ⟨i₃,e₃⟩ := sample_moment (sample_length r ν) p
  obtain ⟨c,hc⟩ : ∃ c, c = momentConstant p*(1+(r:ℝ))^p := ⟨_,rfl⟩
  have hc₀ : 0 < c := by
    rw [hc]; unfold momentConstant; positivity
  rw [← hc] at e₃ ⊢
  obtain ⟨A,hA⟩ : ∃ A : Sample X → ℝ, A = fun s =>
    ∫ w, W w*‖Complex.exp (θ w*Complex.I) - sampleProduct (F w) s‖^2 ∂μ := ⟨_,rfl⟩
  obtain ⟨B,hB⟩ : ∃ B : Sample X → ℝ, B = fun s =>
    ∫ w, V w*‖Complex.exp (θ w*Complex.I) - sampleProduct (F w) s‖^2 ∂μ := ⟨_,rfl⟩
  obtain ⟨L,hL⟩ : ∃ L : Sample X → ℝ, L = fun s => (1+(s.1:ℝ))^p := ⟨_,rfl⟩
  have hA₀ (s) : 0 ≤ A s := by
    rw [hA]; exact integral_nonneg fun w => mul_nonneg (hW₀ w) (sq_nonneg _)
  have hB₀ (s) : 0 ≤ B s := by
    rw [hB]; exact integral_nonneg fun w => mul_nonneg (hV₀ w) (sq_nonneg _)
  have hL₀ (s) : 0 ≤ L s := by rw [hL]; positivity
  rw [← hA] at i₁
  rw [← hB] at i₂
  rw [← hL] at i₃
  have e₁' : ∫ s, A s ∂sampleLaw r ν ≤ a := by rw [hA]; exact e₁.trans_le h₁
  have e₂' : ∫ s, B s ∂sampleLaw r ν ≤ b := by rw [hB]; exact e₂.trans_le h₂
  have e₃' : ∫ s, L s ∂sampleLaw r ν ≤ c := by rw [hL]; exact e₃
  have hi := ((i₁.div_const a).add (i₂.div_const b)).add (i₃.div_const c)
  obtain ⟨s,hs⟩ := exists_le_integral hi
  have hm : ∫ s, (((fun s => A s/a) + fun s => B s/b) + fun s => L s/c) s ∂sampleLaw r ν ≤ 3 := by
    rw [integral_add' ((i₁.div_const a).add (i₂.div_const b)) (i₃.div_const c),
      integral_add' (i₁.div_const a) (i₂.div_const b),integral_div,integral_div,integral_div]
    linarith [(div_le_one ha).mpr e₁',(div_le_one hb).mpr e₂',(div_le_one hc₀).mpr e₃']
  have h₃ : A s/a + B s/b + L s/c ≤ 3 := hs.trans hm
  have p₁ : 0 ≤ A s/a := div_nonneg (hA₀ s) ha.le
  have p₂ : 0 ≤ B s/b := div_nonneg (hB₀ s) hb.le
  have p₃ : 0 ≤ L s/c := div_nonneg (hL₀ s) hc₀.le
  refine ⟨s,?_,?_,?_⟩
  · have := (div_le_iff₀ ha).mp (by linarith : A s/a ≤ 3)
    rwa [hA] at this
  · have := (div_le_iff₀ hb).mp (by linarith : B s/b ≤ 3)
    rwa [hB] at this
  · have := (div_le_iff₀ hc₀).mp (by linarith : L s/c ≤ 3)
    rwa [hL] at this

end Kpz.Profile
