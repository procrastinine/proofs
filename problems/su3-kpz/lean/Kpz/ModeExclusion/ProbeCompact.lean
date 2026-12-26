import Kpz.ModeExclusion.Probes
import Kpz.ModeExclusion.ProbeKeep
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.TightNormed

/-!
# Limits of independent summands

Let the laws `T n` be tight, with characteristic functions converging to that of a law `T∞` whose
probes have a common reading with Gaussian marginals. Suppose that every `T n` has an independent
summand of the form `(a U, a V)`. After passing to a subsequence, the squared characteristic function
of this summand converges to that of a Gaussian (`factor_limit`). The proof symmetrizes all laws, so
that the summand and its complement are tight, and applies `factor_gaussian` to the limit.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace Kpz.ModeExclusion

/-! ### Symmetrized laws -/

section Symmetric

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [SecondCountableTopology V]

/-- The law of the reflected variable. -/
def reflect (b : Measure V) : Measure V := b.map (-(ContinuousLinearMap.id ℝ V))

instance (b : Measure V) [IsProbabilityMeasure b] : IsProbabilityMeasure (reflect b) := by
  unfold reflect; infer_instance

/-- The law of the difference of two independent samples. -/
def symm (b : Measure V) : Measure V := b ∗ reflect b

instance (b : Measure V) [IsProbabilityMeasure b] : IsProbabilityMeasure (symm b) := by
  unfold symm; infer_instance

omit [SecondCountableTopology V] in
lemma charFunDual_reflect (b : Measure V) (v : StrongDual ℝ V) :
    charFunDual (reflect b) v = (starRingEnd ℂ) (charFunDual b v) := by
  rw [reflect, charFunDual_map, charFunDual_apply, charFunDual_apply, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [← Complex.exp_conj]

lemma charFunDual_symm (b : Measure V) [IsProbabilityMeasure b] (v : StrongDual ℝ V) :
    charFunDual (symm b) v = (keep b v : ℝ) := by
  rw [symm, charFunDual_conv, charFunDual_reflect, Complex.mul_conj', keep, Complex.ofReal_pow]

lemma norm_charFunDual_symm (b : Measure V) [IsProbabilityMeasure b] (v : StrongDual ℝ V) :
    ‖charFunDual (symm b) v‖ = keep b v := by
  rw [charFunDual_symm, Complex.norm_real, Real.norm_of_nonneg (keep_nonneg _ _)]

variable [CompleteSpace V]

lemma symm_conv (b c : Measure V) [IsProbabilityMeasure b] [IsProbabilityMeasure c] :
    symm (b ∗ c) = symm b ∗ symm c := by
  refine Measure.ext_of_charFunDual (funext fun v => ?_)
  rw [charFunDual_symm, charFunDual_conv, charFunDual_symm, charFunDual_symm, keep_conv]
  push_cast; rfl

lemma reflect_symm (b : Measure V) [IsProbabilityMeasure b] : reflect (symm b) = symm b := by
  refine Measure.ext_of_charFunDual (funext fun v => ?_)
  rw [charFunDual_reflect, charFunDual_symm, Complex.conj_ofReal]

omit [CompleteSpace V] in
lemma symm_map {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W]
    [BorelSpace W] [SecondCountableTopology W] [CompleteSpace W] (b : Measure V)
    [IsProbabilityMeasure b] (L : V →L[ℝ] W) : symm (b.map L) = (symm b).map L := by
  refine Measure.ext_of_charFunDual (funext fun v => ?_)
  rw [charFunDual_symm, charFunDual_map, charFunDual_symm, keep, keep, charFunDual_map]

omit [CompleteSpace V] in
lemma symm_gaussian (g : Measure V) [CompleteSpace V] [IsGaussian g] : IsGaussian (symm g) := by
  unfold symm reflect; infer_instance

end Symmetric

/-! ### Tightness -/

section Tight

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [FiniteDimensional ℝ V] {κ : Type*}

/-- Uniformly small mass far from the origin. -/
def Tight {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] (μ : κ → Measure V) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ r : ℝ, ∀ n, μ n {x | r < ‖x‖} ≤ ε

omit [BorelSpace V] in
lemma tight_iff (μ : κ → Measure V) : Tight μ ↔ IsTightMeasureSet (range μ) := by
  have := FiniteDimensional.proper_real V
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  constructor
  · intro h ε hε
    obtain ⟨r, hr⟩ := h ε hε
    refine ⟨Metric.closedBall 0 r, isCompact_closedBall _ _, ?_⟩
    rintro _ ⟨n, rfl⟩
    refine (measure_mono fun x hx => ?_).trans (hr n)
    simpa using hx
  · intro h ε hε
    obtain ⟨K, hK, h⟩ := h ε hε
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
    have hs : {x : V | r < ‖x‖} ⊆ Kᶜ := fun x hx hxK => by
      have := hr hxK
      simp only [Metric.mem_closedBall, dist_zero_right] at this
      exact absurd (show r < ‖x‖ from hx) (not_lt.2 this)
    exact ⟨r, fun n => (measure_mono hs).trans (h _ ⟨n, rfl⟩)⟩

omit [BorelSpace V] [FiniteDimensional ℝ V] [NormedSpace ℝ V] in
lemma Tight.comp {μ : κ → Measure V} (h : Tight μ) {κ' : Type*} (φ : κ' → κ) : Tight (μ ∘ φ) :=
  fun ε hε => (h ε hε).imp fun _ hr n => hr (φ n)

omit [FiniteDimensional ℝ V] [BorelSpace V] [NormedSpace ℝ V] in
lemma Tight.of_le {W : Type*} [NormedAddCommGroup W] [MeasurableSpace W] {μ : κ → Measure V}
    {μ' : κ → Measure W} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : ∀ r n, μ' n {x | 2 * r < ‖x‖} ≤ C * μ n {x | r < ‖x‖})
    (hμ : Tight μ) : Tight μ' := by
  intro ε hε
  obtain ⟨r, hr⟩ := hμ (ε / (C + 1)) (ENNReal.div_pos hε.ne' (by simp [hC]))
  refine ⟨2 * r, fun n => (h r n).trans ?_⟩
  calc C * μ n {x | r < ‖x‖} ≤ (C + 1) * (ε / (C + 1)) :=
        mul_le_mul' le_self_add (hr n)
    _ ≤ ε := ENNReal.mul_div_le

omit [FiniteDimensional ℝ V] in
lemma reflect_ball (b : Measure V) (r : ℝ) : reflect b {x | r < ‖x‖} = b {x | r < ‖x‖} := by
  rw [reflect, Measure.map_apply (by fun_prop) (measurableSet_lt measurable_const measurable_norm)]
  congr 1; ext x; simp

lemma conv_ball (b c : Measure V) [IsProbabilityMeasure b] [IsProbabilityMeasure c] (r : ℝ) :
    (b ∗ c) {x | 2 * r < ‖x‖} ≤ b {x | r < ‖x‖} + c {x | r < ‖x‖} := by
  have hm : ∀ s : ℝ, MeasurableSet {x : V | s < ‖x‖} := fun s =>
    measurableSet_lt measurable_const measurable_norm
  rw [Measure.conv, Measure.map_apply (by fun_prop) (hm _)]
  have h1 : (b.prod c) (Prod.fst ⁻¹' {x | r < ‖x‖}) = b {x | r < ‖x‖} := by
    rw [← Measure.map_apply measurable_fst (hm _), Measure.map_fst_prod]; simp
  have h2 : (b.prod c) (Prod.snd ⁻¹' {x | r < ‖x‖}) = c {x | r < ‖x‖} := by
    rw [← Measure.map_apply measurable_snd (hm _), Measure.map_snd_prod]; simp
  rw [← h1, ← h2]
  refine (measure_mono fun p hp => ?_).trans (measure_union_le _ _)
  by_contra hcon
  simp only [mem_union, mem_preimage, mem_ofPred_eq, not_or, not_lt] at hcon
  have h3 : 2 * r < ‖p.1 + p.2‖ := hp
  linarith [norm_add_le p.1 p.2, hcon.1, hcon.2]

/-- A summand with a symmetric complement is at most twice as spread out as the sum. -/
lemma summand_ball (b c : Measure V) [IsProbabilityMeasure b] [IsProbabilityMeasure c]
    (hc : reflect c = c) (r : ℝ) : b {x | r < ‖x‖} ≤ 2 * (b ∗ c) {x | r < ‖x‖} := by
  have hm : ∀ s : ℝ, MeasurableSet {x : V | s < ‖x‖} := fun s =>
    measurableSet_lt measurable_const measurable_norm
  have h1 : (b.prod c) (Prod.fst ⁻¹' {x | r < ‖x‖}) = b {x | r < ‖x‖} := by
    rw [← Measure.map_apply measurable_fst (hm _), Measure.map_fst_prod]; simp
  have h2 : (b.prod c) {p | r < ‖p.1 + p.2‖} = (b ∗ c) {x | r < ‖x‖} := by
    rw [Measure.conv, Measure.map_apply (by fun_prop) (hm _)]; rfl
  have h3 : (b.prod c) {p | r < ‖p.1 - p.2‖} = (b ∗ c) {x | r < ‖x‖} := by
    conv_rhs => rw [← hc]
    rw [Measure.conv, Measure.map_apply (by fun_prop) (hm _), reflect]
    have h4 : b.prod (c.map (-(ContinuousLinearMap.id ℝ V))) =
        (b.prod c).map (Prod.map id (-(ContinuousLinearMap.id ℝ V))) := by
      rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id]
    rw [h4, Measure.map_apply (by fun_prop) ((by fun_prop : Measurable fun x : V × V => x.1 + x.2) (hm _))]
    congr 1; ext p; simp [sub_eq_add_neg]
  rw [← h1, two_mul]
  conv_rhs => rw [← h2]
  nth_rewrite 2 [h2]
  rw [← h3]
  refine (measure_mono fun p hp => ?_).trans (measure_union_le _ _)
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hcon
  have h5 : r < ‖p.1‖ := hp
  have h6 : (2 : ℝ) • p.1 = (p.1 + p.2) + (p.1 - p.2) := by module
  have h7 := norm_add_le (p.1 + p.2) (p.1 - p.2)
  rw [← h6, norm_smul, Real.norm_of_nonneg (by norm_num)] at h7
  linarith [hcon.1, hcon.2]

lemma Tight.symm {b : κ → Measure V} [∀ n, IsProbabilityMeasure (b n)] (h : Tight b) :
    Tight fun n => ModeExclusion.symm (b n) := by
  refine h.of_le (C := 2) (by simp) fun r n => ?_
  refine (conv_ball _ _ r).trans ?_
  rw [reflect_ball, two_mul]

lemma Tight.summand {b c : κ → Measure V} [∀ n, IsProbabilityMeasure (b n)]
    [∀ n, IsProbabilityMeasure (c n)] (hc : ∀ n, reflect (c n) = c n)
    (h : Tight fun n => b n ∗ c n) : Tight b := by
  intro ε hε
  obtain ⟨r, hr⟩ := h (ε / 2) (ENNReal.div_pos hε.ne' (by simp))
  refine ⟨r, fun n => (summand_ball _ _ (hc n) r).trans ?_⟩
  calc 2 * (b n ∗ c n) {x | r < ‖x‖} ≤ 2 * (ε / 2) := by gcongr; exact hr n
    _ ≤ ε := ENNReal.mul_div_le

omit [NormedSpace ℝ V] [BorelSpace V] [FiniteDimensional ℝ V] in
/-- A probability law as a point of the space of laws. -/
def law (μ : Measure V) [IsProbabilityMeasure μ] : ProbabilityMeasure V := ⟨μ, inferInstance⟩

/-- Tight sequences of laws have weakly convergent subsequences. -/
lemma Tight.subseq {μ : ℕ → Measure V} [∀ n, IsProbabilityMeasure (μ n)] (h : Tight μ) :
    ∃ (μ' : ProbabilityMeasure V) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => law (μ (φ n))) atTop (𝓝 μ') := by
  have hK := isCompact_closure_of_isTightMeasureSet
    (S := range fun n => law (μ n)) (by
      refine ((tight_iff μ).1 h).subset ?_
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩)
  obtain ⟨μ', -, φ, hφ, h⟩ := hK.tendsto_subseq fun n => subset_closure ⟨n, rfl⟩
  exact ⟨μ', φ, hφ, h⟩

omit [FiniteDimensional ℝ V] in
lemma tendsto_charFunDual {μ : ℕ → ProbabilityMeasure V} {μ' : ProbabilityMeasure V}
    (h : Tendsto μ atTop (𝓝 μ')) (v : StrongDual ℝ V) :
    Tendsto (fun n => charFunDual (μ n : Measure V) v) atTop (𝓝 (charFunDual (μ' : Measure V) v)) :=
  (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 h
    (BoundedContinuousFunction.ofNormedAddCommGroup (fun x => Complex.exp (v x * Complex.I))
      (by fun_prop) 1 fun x => by rw [Complex.norm_exp_ofReal_mul_I])

omit [FiniteDimensional ℝ V] in
/-- The direction of the characteristic function may vary along a tight sequence. -/
lemma tendsto_charFunDual_varying {μ : ℕ → ProbabilityMeasure V} {μ' : ProbabilityMeasure V}
    (h : Tendsto μ atTop (𝓝 μ')) (ht : Tight fun n => (μ n : Measure V))
    {w : ℕ → StrongDual ℝ V} {w' : StrongDual ℝ V} (hw : Tendsto w atTop (𝓝 w')) :
    Tendsto (fun n => charFunDual (μ n : Measure V) (w n)) atTop
      (𝓝 (charFunDual (μ' : Measure V) w')) := by
  have key : Tendsto (fun n => charFunDual (μ n : Measure V) (w n) - charFunDual (μ n : Measure V) w')
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨r, hr⟩ := ht (ENNReal.ofReal (ε / 8)) (by simpa using by linarith)
    have h1 : Tendsto (fun n => ‖w n - w'‖ * |r|) atTop (𝓝 (0 * |r|)) :=
      (tendsto_iff_norm_sub_tendsto_zero.1 hw).mul_const _
    rw [zero_mul] at h1
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 h1) (ε / 2) (by linarith)
    refine ⟨N, fun n hn => ?_⟩
    have h2 : ‖w n - w'‖ * |r| < ε / 2 := by
      have := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    have hint : ∀ u : StrongDual ℝ V, Integrable (fun x => Complex.exp (u x * Complex.I))
        (μ n : Measure V) := fun u =>
      (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => by
        rw [Complex.norm_exp_ofReal_mul_I])
    have hms : MeasurableSet {x : V | r < ‖x‖} := measurableSet_lt measurable_const measurable_norm
    rw [dist_zero_right, charFunDual_apply, charFunDual_apply, ← integral_sub (hint _) (hint _)]
    have hb : ∀ x, ‖Complex.exp (w n x * Complex.I) - Complex.exp (w' x * Complex.I)‖ ≤
        ‖w n - w'‖ * |r| + {x : V | r < ‖x‖}.indicator (fun _ => (2 : ℝ)) x := by
      intro x
      by_cases hx : r < ‖x‖
      · rw [indicator_of_mem (show x ∈ {x : V | r < ‖x‖} from hx)]
        have := norm_sub_le (Complex.exp (w n x * Complex.I)) (Complex.exp (w' x * Complex.I))
        rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I] at this
        have h3 : 0 ≤ ‖w n - w'‖ * |r| := by positivity
        linarith
      · rw [indicator_of_notMem (show x ∉ {x : V | r < ‖x‖} from hx), add_zero]
        have h3 : ‖Complex.exp (w n x * Complex.I) - Complex.exp (w' x * Complex.I)‖ ≤
            ‖w n x - w' x‖ := by
          have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := w n x - w' x)
          have e : Complex.exp (w n x * Complex.I) - Complex.exp (w' x * Complex.I) =
              Complex.exp (w' x * Complex.I) *
                (Complex.exp (Complex.I * ((w n x - w' x : ℝ) : ℂ)) - 1) := by
            rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
          rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
          exact this
        refine h3.trans ?_
        rw [← _root_.sub_apply]
        exact ((w n - w').le_opNorm x).trans (mul_le_mul_of_nonneg_left
          ((not_lt.1 hx).trans (le_abs_self r)) (norm_nonneg _))
    have hi : Integrable (fun x => ‖w n - w'‖ * |r| +
        {x : V | r < ‖x‖}.indicator (fun _ => (2 : ℝ)) x) (μ n : Measure V) :=
      (integrable_const _).add ((integrable_const _).indicator hms)
    have h4 := norm_integral_le_of_norm_le hi (ae_of_all _ hb)
    refine h4.trans_lt ?_
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hms), integral_const,
      integral_indicator_const _ hms]
    have h5 : (μ n : Measure V).real {x | r < ‖x‖} ≤ ε / 8 :=
      ENNReal.toReal_le_of_le_ofReal (by linarith) (hr n)
    simp only [probReal_univ, smul_eq_mul, one_mul]
    linarith
  have h0 := key.add (tendsto_charFunDual h w')
  simpa using h0

end Tight

/-! ### The limit of a summand -/

section Limit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma norm_pairOf {a : E} (ha : ‖a‖ = 1) (p : ℝ × ℝ) : ‖pairOf a p‖ = ‖p‖ := by
  rw [pairOf_apply, Prod.norm_mk, norm_smul, norm_smul, ha, mul_one, mul_one, Prod.norm_def]

/-- The fixed vector of a summand can be normalized. -/
lemma unit_direction [Nontrivial E] (a : E) (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν] :
    ∃ (a' : E) (ν' : Measure (ℝ × ℝ)), ‖a'‖ = 1 ∧ IsProbabilityMeasure ν' ∧
      ν'.map (pairOf a') = ν.map (pairOf a) := by
  by_cases ha : a = 0
  · obtain ⟨a', ha'⟩ := exists_norm_eq E (zero_le_one' ℝ)
    refine ⟨a', ν.map (0 : ℝ × ℝ →L[ℝ] ℝ × ℝ), ha', inferInstance, ?_⟩
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; funext p; simp [ha]
  · refine ⟨‖a‖⁻¹ • a, ν.map (‖a‖ • ContinuousLinearMap.id ℝ (ℝ × ℝ)), ?_, inferInstance, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 ha)]
    · rw [Measure.map_map (by fun_prop) (by fun_prop)]
      have h : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
      congr 1; funext p
      simp only [Function.comp, pairOf_apply, smul_smul]
      ext <;> simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul] <;> congr 1 <;> field_simp

lemma CommonReading.symm {ℓ : ι → StrongDual ℝ E} {T : Measure (E × E)} [IsProbabilityMeasure T]
    {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π] (h : CommonReading ℓ T π) :
    CommonReading ℓ (ModeExclusion.symm T) (ModeExclusion.symm π) where
  law i := by rw [← symm_map, h.law i]
  first := by
    have := h.first
    have e := symm_map π (ContinuousLinearMap.fst ℝ ℝ ℝ)
    rw [ContinuousLinearMap.coe_fst'] at e
    rw [← e]; exact symm_gaussian _
  second := by
    have := h.second
    have e := symm_map π (ContinuousLinearMap.snd ℝ ℝ ℝ)
    rw [ContinuousLinearMap.coe_snd'] at e
    rw [← e]; exact symm_gaussian _

/-- **Along a subsequence the squared characteristic function of an independent summand becomes
Gaussian.** -/
theorem factor_limit [Nontrivial E] {ℓ : ι → StrongDual ℝ E} (hℓ : Sweeps ℓ)
    {T : ℕ → Measure (E × E)} [∀ n, IsProbabilityMeasure (T n)] (ht : Tight T)
    {T' : Measure (E × E)} [IsProbabilityMeasure T'] {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π]
    (hlim : ∀ v, Tendsto (fun n => keep (T n) v) atTop (𝓝 (keep T' v)))
    (hπ : CommonReading ℓ T' π) (a : ℕ → E) (ν : ℕ → Measure (ℝ × ℝ))
    [∀ n, IsProbabilityMeasure (ν n)] (ρ : ℕ → Measure (E × E)) [∀ n, IsProbabilityMeasure (ρ n)]
    (h : ∀ n, T n = (ν n).map (pairOf (a n)) ∗ ρ n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ v, ∃ q : ℝ,
      Tendsto (fun n => keep ((ν (φ n)).map (pairOf (a (φ n)))) v) atTop (𝓝 (Real.exp (-q))) ∧
      Tendsto (fun n => keep ((ν (φ n)).map (pairOf (a (φ n)))) ((2 : ℝ) • v)) atTop
        (𝓝 (Real.exp (-(4 * q)))) := by
  choose a' ν' ha' hν' e' using fun n => unit_direction (a n) (ν n)
  simp only [← e'] at h ⊢
  -- the symmetrized summand and its complement are tight
  have hdec : ∀ n, symm (T n) = (symm (ν' n)).map (pairOf (a' n)) ∗ symm (ρ n) := fun n => by
    rw [h n, symm_conv, symm_map]
  have hT : Tight fun n => (symm (ν' n)).map (pairOf (a' n)) ∗ symm (ρ n) := by
    simp only [← hdec]; exact ht.symm
  have hβ0 : Tight fun n => (symm (ν' n)).map (pairOf (a' n)) :=
    hT.summand fun n => reflect_symm _
  have hβ : Tight fun n => symm (ν' n) := by
    intro ε hε
    obtain ⟨r, hr⟩ := hβ0 ε hε
    refine ⟨r, fun n => le_of_eq_of_le ?_ (hr n)⟩
    rw [Measure.map_apply (by fun_prop) (measurableSet_lt measurable_const measurable_norm)]
    congr 1; ext p
    simp only [mem_ofPred_eq, mem_preimage, norm_pairOf (ha' n)]
  have hσ : Tight fun n => symm (ρ n) := by
    refine Tight.summand (c := fun n => (symm (ν' n)).map (pairOf (a' n))) (fun n => ?_) ?_
    · rw [← symm_map]; exact reflect_symm _
    · simpa only [Measure.conv_comm] using hT
  -- extraction
  obtain ⟨β, φ₁, hφ₁, h1⟩ := hβ.subseq
  obtain ⟨σ, φ₂, hφ₂, h2⟩ := (show Tight fun n => symm (ρ (φ₁ n)) from hσ.comp φ₁).subseq
  obtain ⟨b, hb, φ₃, hφ₃, h3⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq
    (x := fun n => a' (φ₁ (φ₂ n))) fun n => by simp [ha']
  have hb1 : ‖b‖ = 1 := by simpa using hb
  obtain ⟨φ, hφdef⟩ : ∃ φ, φ = fun n => φ₁ (φ₂ (φ₃ n)) := ⟨_, rfl⟩
  have hφ : StrictMono φ := by rw [hφdef]; exact hφ₁.comp (hφ₂.comp hφ₃)
  have hν1 : Tendsto (fun n => law (symm (ν' (φ n)))) atTop (𝓝 β) := by
    rw [hφdef]; exact h1.comp (hφ₂.comp hφ₃).tendsto_atTop
  have hρ1 : Tendsto (fun n => law (symm (ρ (φ n)))) atTop (𝓝 σ) := by
    rw [hφdef]; exact h2.comp hφ₃.tendsto_atTop
  have ha1 : Tendsto (fun n => a' (φ n)) atTop (𝓝 b) := by rw [hφdef]; exact h3
  have hdir : ∀ v : StrongDual ℝ (E × E),
      Tendsto (fun n => v ∘L pairOf (a' (φ n))) atTop (𝓝 (v ∘L pairOf b)) := by
    intro v
    have hc : Continuous fun a : E => v ∘L pairOf a := by
      have e : (fun a : E => v ∘L pairOf a) = fun a =>
          v (a, 0) • ContinuousLinearMap.fst ℝ ℝ ℝ + v (0, a) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
        funext a
        refine ContinuousLinearMap.ext fun p => ?_
        have h4 : pairOf a p = p.1 • (a, (0 : E)) + p.2 • ((0 : E), a) := by
          rw [pairOf_apply]; ext <;> simp
        change v (pairOf a p) = v (a, 0) * p.1 + v (0, a) * p.2
        rw [h4, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        ring
      rw [e]
      fun_prop
    exact (hc.tendsto b).comp ha1
  have hfac : ∀ v, Tendsto (fun n => charFunDual (symm (ν' (φ n))) (v ∘L pairOf (a' (φ n)))) atTop
      (𝓝 (charFunDual (β : Measure (ℝ × ℝ)) (v ∘L pairOf b))) := fun v =>
    tendsto_charFunDual_varying hν1 (hβ.comp φ) (hdir v)
  -- the limit of the laws has the limiting summand
  have hsum : symm T' = (β : Measure (ℝ × ℝ)).map (pairOf b) ∗ (σ : Measure (E × E)) := by
    refine Measure.ext_of_charFunDual (funext fun v => ?_)
    rw [charFunDual_symm, charFunDual_conv, charFunDual_map]
    refine tendsto_nhds_unique
      ((Complex.continuous_ofReal.tendsto _).comp ((hlim v).comp hφ.tendsto_atTop)) ?_
    refine ((hfac v).mul (tendsto_charFunDual hρ1 v)).congr fun n => ?_
    simp only [Function.comp]
    rw [← charFunDual_symm, hdec, charFunDual_conv, charFunDual_map]
    rfl
  have hG : IsGaussian (β : Measure (ℝ × ℝ)) :=
    factor_gaussian hℓ hπ.symm (norm_ne_zero_iff.1 (by rw [hb1]; exact one_ne_zero)) hsum
  have hval : ∀ w : StrongDual ℝ (ℝ × ℝ), ‖charFunDual (β : Measure (ℝ × ℝ)) w‖ =
      Real.exp (-(Var[w; (β : Measure (ℝ × ℝ))] / 2)) := fun w => by
    have h4 : ‖charFunDual (β : Measure (ℝ × ℝ)) w‖ ^ 2 =
        Real.exp (-(Var[w; (β : Measure (ℝ × ℝ))] / 2)) ^ 2 := by
      have := keep_gaussian (β : Measure (ℝ × ℝ)) w
      rw [keep] at this
      rw [this, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    exact (pow_left_inj₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).1 h4
  have hkeep : ∀ n v, keep ((ν' (φ n)).map (pairOf (a' (φ n)))) v =
      ‖charFunDual (symm (ν' (φ n))) (v ∘L pairOf (a' (φ n)))‖ := fun n v => by
    rw [← norm_charFunDual_symm, symm_map, charFunDual_map]
  refine ⟨φ, hφ, fun v => ⟨Var[v ∘L pairOf b; (β : Measure (ℝ × ℝ))] / 2, ?_, ?_⟩⟩
  · simp only [hkeep]
    rw [← hval]
    exact (hfac v).norm
  · simp only [hkeep]
    have h5 : Var[(((2 : ℝ) • v) ∘L pairOf b : StrongDual ℝ (ℝ × ℝ)); (β : Measure (ℝ × ℝ))] =
        2 ^ 2 * Var[v ∘L pairOf b; (β : Measure (ℝ × ℝ))] := by
      rw [← variance_const_mul]; rfl
    have h6 := (hfac ((2 : ℝ) • v)).norm
    rw [hval, h5] at h6
    convert! h6 using 2
    congr 1; ring

end Limit

end Kpz.ModeExclusion
