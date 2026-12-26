import Kpz.ModeExclusion.ProbeCompact
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Algebra.BigOperators.Option

/-!
# Weak limits of sums of independent modes

Consider sums `S n` of independent contributions `(a U, a V)`, each with its own fixed vector `a`, and
an optional independent Gaussian vector. The number, directions and laws of the contributions vary
with `n`. If the readings of `S n` by probes that sweep intervals converge to one common law with
Gaussian marginals, this law is jointly Gaussian (`modes_limit_gaussian`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal

namespace Kpz.ModeExclusion

/-! ### Products of squared characteristic functions -/

section Products

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [SecondCountableTopology V] [CompleteSpace V]

omit [SecondCountableTopology V] in
lemma keep_gaussian_pos (g : Measure V) [IsGaussian g] (v : StrongDual ℝ V) : 0 < keep g v := by
  rw [keep_gaussian]; exact Real.exp_pos _

omit [SecondCountableTopology V] in
lemma log_keep_gaussian_add (g : Measure V) [IsGaussian g] (v w : StrongDual ℝ V) :
    -Real.log (keep g (v + w)) ≤ 2 * (-Real.log (keep g v) + -Real.log (keep g w)) := by
  simp only [keep_gaussian, Real.log_exp, neg_neg]
  have hv := IsGaussian.memLp_dual g v 2 (by simp)
  have hw := IsGaussian.memLp_dual g w 2 (by simp)
  have h1 := variance_add hv hw
  have h2 := variance_sub hv hw
  have h3 := variance_nonneg (v - w : V → ℝ) g
  have h4 : ((v + w : StrongDual ℝ V) : V → ℝ) = (v : V → ℝ) + w := rfl
  rw [h4, h1]
  linarith

/-- Every sequence of factors has a subsequence with a Gaussian limit. -/
def GaussianFactors (s : ℕ → Finset ℕ) (b : ℕ → ℕ → Measure V) : Prop :=
  ∀ n j : ℕ → ℕ, StrictMono n → (∀ k, j k ∈ s (n k)) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ v, ∃ q : ℝ,
    Tendsto (fun k => keep (b (n (φ k)) (j (φ k))) v) atTop (𝓝 (Real.exp (-q))) ∧
    Tendsto (fun k => keep (b (n (φ k)) (j (φ k))) ((2 : ℝ) • v)) atTop (𝓝 (Real.exp (-(4 * q))))

variable {s : ℕ → Finset ℕ} {b : ℕ → ℕ → Measure V}

omit [BorelSpace V] [SecondCountableTopology V] [CompleteSpace V] in
/-- The factors are uniformly close to Gaussian ones. -/
lemma GaussianFactors.deviation (h : GaussianFactors s b) (v : StrongDual ℝ V) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ j ∈ s n, |deviation (keep (b n j) v) (keep (b n j) ((2 : ℝ) • v))| ≤ η := by
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨n, hn, h1⟩ := extraction_of_frequently_atTop hcon
  push Not at h1
  choose j hj h1 using h1
  obtain ⟨φ, -, h2⟩ := h n j hn hj
  obtain ⟨q, h3, h4⟩ := h2 v
  have h5 := (((Real.continuousAt_log (Real.exp_pos _).ne').tendsto.comp h4).sub
    (((Real.continuousAt_log (Real.exp_pos _).ne').tendsto.comp h3).const_mul 4)).abs
  rw [Real.log_exp, Real.log_exp, show |(-(4 * q) - 4 * -q)| = 0 by rw [abs_eq_zero]; ring] at h5
  obtain ⟨k, hk⟩ := (h5.eventually (gt_mem_nhds hη)).exists
  exact absurd (h1 (φ k)) (not_lt.2 hk.le)

omit [BorelSpace V] [SecondCountableTopology V] [CompleteSpace V] in
/-- The factors are uniformly bounded away from zero. -/
lemma GaussianFactors.lower (h : GaussianFactors s b) (v : StrongDual ℝ V) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ᶠ n in atTop, ∀ j ∈ s n, ε ≤ keep (b n j) v := by
  by_contra hcon
  push Not at hcon
  obtain ⟨n, hn, h1⟩ := extraction_forall_of_frequently
    (P := fun k n => ∃ j ∈ s n, keep (b n j) v < 1 / ((k : ℝ) + 1)) fun k =>
      hcon (1 / ((k : ℝ) + 1)) (by positivity) (by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
  choose j hj h1 using h1
  obtain ⟨φ, hφ, h2⟩ := h n j hn hj
  obtain ⟨q, h3, -⟩ := h2 v
  have h4 : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  exact absurd (le_of_tendsto_of_tendsto h3 h4 (Eventually.of_forall fun k => (h1 (φ k)).le))
    (not_le.2 (Real.exp_pos _))

/-- **A limit of products of such factors which satisfies the Gaussian identity in two directions
satisfies it in their sum.** -/
theorem gaussian_identity_add [∀ n j, IsProbabilityMeasure (b n j)] (hb : GaussianFactors s b)
    (g : ℕ → Measure V) [∀ n, IsGaussian (g n)] {T : ℕ → Measure V}
    (hT : ∀ n v, keep (T n) v = keep (g n) v * ∏ j ∈ s n, keep (b n j) v)
    {K : StrongDual ℝ V → ℝ} (hK : ∀ v, Tendsto (fun n => keep (T n) v) atTop (𝓝 (K v)))
    {v w : StrongDual ℝ V} (hv : 0 < K v) (hw : 0 < K w) (hv2 : K ((2 : ℝ) • v) = K v ^ 4)
    (hw2 : K ((2 : ℝ) • w) = K w ^ 4) :
    0 < K (v + w) ∧ K ((2 : ℝ) • (v + w)) = K (v + w) ^ 4 := by
  -- positivity of all factors
  have hpos : ∀ u, ∀ᶠ n in atTop, ∀ j ∈ s n, 0 < keep (b n j) u := fun u => by
    obtain ⟨ε, h0, -, h⟩ := hb.lower u
    exact h.mono fun n hn j hj => h0.trans_le (hn j hj)
  have hlog : ∀ u, ∀ᶠ n in atTop, Real.log (keep (T n) u) =
      Real.log (keep (g n) u) + ∑ j ∈ s n, Real.log (keep (b n j) u) := fun u =>
    (hpos u).mono fun n hn => by
      rw [hT, Real.log_mul (keep_gaussian_pos _ _).ne' (prod_pos hn).ne',
        Real.log_prod fun j hj => (hn j hj).ne']
  have hTpos : ∀ u, ∀ᶠ n in atTop, 0 < keep (T n) u := fun u => (hpos u).mono fun n hn => by
    rw [hT]; exact mul_pos (keep_gaussian_pos _ _) (prod_pos hn)
  have hdev : ∀ u, ∀ᶠ n in atTop, ∑ j ∈ s n, deviation (keep (b n j) u) (keep (b n j) ((2 : ℝ) • u)) =
      Real.log (keep (T n) ((2 : ℝ) • u)) - 4 * Real.log (keep (T n) u) := fun u => by
    filter_upwards [hlog u, hlog ((2 : ℝ) • u)] with n h1 h2
    rw [h1, h2, keep_gaussian_double, Real.log_pow]
    simp only [deviation, sum_sub_distrib, ← mul_sum]
    push_cast; ring
  have hgood : ∀ u, 0 < K u → K ((2 : ℝ) • u) = K u ^ 4 → Tendsto (fun n =>
      Real.log (keep (T n) ((2 : ℝ) • u)) - 4 * Real.log (keep (T n) u)) atTop (𝓝 0) := by
    intro u h0 h2
    have h3 := ((Real.continuousAt_log (by rw [h2]; positivity)).tendsto.comp (hK ((2 : ℝ) • u))).sub
      (((Real.continuousAt_log h0.ne').tendsto.comp (hK u)).const_mul 4)
    rw [h2, Real.log_pow] at h3
    simpa using h3
  -- the total cost is bounded
  obtain ⟨C, hCdef⟩ : ∃ C, C = -Real.log (K v / 2) + -Real.log (K w / 2) := ⟨_, rfl⟩
  have hlow : ∀ u, 0 < K u → ∀ᶠ n in atTop, -Real.log (keep (T n) u) ≤ -Real.log (K u / 2) :=
    fun u hu => ((hK u).eventually (lt_mem_nhds (half_lt_self hu))).mono fun n hn =>
      neg_le_neg (Real.log_le_log (by linarith) hn.le)
  have hsum : ∀ᶠ n in atTop, -(∑ j ∈ s n, Real.log (keep (b n j) v)) +
      -(∑ j ∈ s n, Real.log (keep (b n j) w)) ≤ C ∧
      -Real.log (keep (g n) v) + -Real.log (keep (g n) w) ≤ C := by
    filter_upwards [hlog v, hlog w, hlow v hv, hlow w hw] with n h1 h2 h3 h4
    have g1 := Real.log_nonpos (keep_nonneg _ _) (keep_le_one (g n) v)
    have g2 := Real.log_nonpos (keep_nonneg _ _) (keep_le_one (g n) w)
    have s1 : ∑ j ∈ s n, Real.log (keep (b n j) v) ≤ 0 :=
      sum_nonpos fun j _ => Real.log_nonpos (keep_nonneg _ _) (keep_le_one _ _)
    have s2 : ∑ j ∈ s n, Real.log (keep (b n j) w) ≤ 0 :=
      sum_nonpos fun j _ => Real.log_nonpos (keep_nonneg _ _) (keep_le_one _ _)
    constructor <;> linarith
  have hfac : ∀ᶠ n in atTop, ∃ f : {j // j ∈ s n} → Factor,
      (∀ j, (f j).k 0 = keep (b n j) v ∧ (f j).k₂ 0 = keep (b n j) ((2 : ℝ) • v)) ∧
      (∀ j, (f j).k 1 = keep (b n j) w ∧ (f j).k₂ 1 = keep (b n j) ((2 : ℝ) • w)) ∧
      (∀ j, (f j).k 2 = keep (b n j) (v + w) ∧ (f j).k₂ 2 = keep (b n j) ((2 : ℝ) • (v + w))) ∧
      ∑ j ∈ (s n).attach, (f j).cost ≤ C := by
    filter_upwards [hpos v, hpos w, hpos (v + w), hsum] with n h1 h2 h3 h4
    refine ⟨fun j => factorOf (b n j) v w (h1 j j.2) (h2 j j.2) (h3 j j.2), fun j => ⟨rfl, rfl⟩,
      fun j => ⟨rfl, rfl⟩, fun j => ⟨rfl, rfl⟩, ?_⟩
    refine (sum_le_sum fun j _ => Factor.cost_le_log _).trans (le_trans (le_of_eq ?_) h4.1)
    rw [sum_sub_distrib, sum_neg_distrib, sub_eq_add_neg]
    exact congrArg₂ (fun x y => -x + -y) (sum_attach (s n) fun j => Real.log (keep (b n j) v))
      (sum_attach (s n) fun j => Real.log (keep (b n j) w))
  have hC0 : 0 ≤ C := by
    obtain ⟨n, f, -, -, -, h⟩ := hfac.exists
    exact (sum_nonneg fun j _ => (f j).cost_nonneg).trans h
  -- the deviation in the direction of the sum tends to zero
  have hzero : Tendsto (fun n => Real.log (keep (T n) ((2 : ℝ) • (v + w))) -
      4 * Real.log (keep (T n) (v + w))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop']
    intro κ hκ
    obtain ⟨δ, hδ0, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 16 ∧ 17 * (160 * δ * C) ≤ κ / 4 := by
      refine ⟨min (1 / 16) (κ / (4 * 17 * 160 * (C + 1))), by positivity, min_le_left _ _, ?_⟩
      have h1 := min_le_right (1 / 16) (κ / (4 * 17 * 160 * (C + 1)))
      rw [le_div_iff₀ (by positivity)] at h1
      have h2 : 0 < min (1 / 16) (κ / (4 * 17 * 160 * (C + 1))) := by positivity
      nlinarith
    obtain ⟨η, hη0, hη1⟩ : ∃ η : ℝ, 0 < η ∧ 17 * (C / δ * η) ≤ κ / 4 := by
      refine ⟨κ / (4 * 17 * (C / δ + 1)), by positivity, ?_⟩
      have h1 : 0 ≤ C / δ := by positivity
      have h2 : κ / (4 * 17 * (C / δ + 1)) * (4 * 17 * (C / δ + 1)) = κ :=
        div_mul_cancel₀ _ (by positivity)
      have h3 : 0 < κ / (4 * 17 * (C / δ + 1)) := by positivity
      nlinarith
    have hθ : ∀ u, 0 < K u → K ((2 : ℝ) • u) = K u ^ 4 → ∀ᶠ n in atTop,
        |∑ j ∈ s n, deviation (keep (b n j) u) (keep (b n j) ((2 : ℝ) • u))| ≤ κ / (4 * 17) := by
      intro u h0 h2
      filter_upwards [hdev u, (hgood u h0 h2).abs.eventually
        (gt_mem_nhds (by rw [abs_zero]; positivity : |(0:ℝ)| < κ / (4 * 17)))] with n h3 h4
      rw [h3]; exact h4.le
    have hall := ((hb.deviation v hη0).and ((hb.deviation w hη0).and (hb.deviation (v + w) hη0))).and
      ((hθ v hv hv2).and ((hθ w hw hw2).and (hfac.and (hdev (v + w)))))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hall
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨⟨d0, d1, d2⟩, t0, t1, ⟨f, f0, f1, f2, hf⟩, e⟩ := hN n hn.le
    have e0 : ∑ j ∈ (s n).attach, ModeExclusion.deviation ((f j).k 0) ((f j).k₂ 0) =
        ∑ j ∈ s n, ModeExclusion.deviation (keep (b n j) v) (keep (b n j) ((2 : ℝ) • v)) := by
      rw [← sum_attach (s n)]
      exact sum_congr rfl fun j _ => by rw [(f0 j).1, (f0 j).2]
    have e1 : ∑ j ∈ (s n).attach, ModeExclusion.deviation ((f j).k 1) ((f j).k₂ 1) =
        ∑ j ∈ s n, ModeExclusion.deviation (keep (b n j) w) (keep (b n j) ((2 : ℝ) • w)) := by
      rw [← sum_attach (s n)]
      exact sum_congr rfl fun j _ => by rw [(f1 j).1, (f1 j).2]
    have e2 : ∑ j ∈ (s n).attach, ModeExclusion.deviation ((f j).k 2) ((f j).k₂ 2) =
        ∑ j ∈ s n, ModeExclusion.deviation (keep (b n j) (v + w))
          (keep (b n j) ((2 : ℝ) • (v + w))) := by
      rw [← sum_attach (s n)]
      exact sum_congr rfl fun j _ => by rw [(f2 j).1, (f2 j).2]
    have h := array_bound (θ := κ / (4 * 17)) (s n).attach f hδ0 hδ1 hη0.le hf (fun j _ => by
      refine Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_one.2 ?_⟩⟩
      · rw [(f0 j).1, (f0 j).2]; exact d0 j j.2
      · change |ModeExclusion.deviation ((f j).k 1) ((f j).k₂ 1)| ≤ η
        rw [(f1 j).1, (f1 j).2]; exact d1 j j.2
      · change |ModeExclusion.deviation ((f j).k 2) ((f j).k₂ 2)| ≤ η
        rw [(f2 j).1, (f2 j).2]; exact d2 j j.2) (by rw [e0]; exact t0) (by rw [e1]; exact t1)
    rw [e2, e] at h
    rw [Real.dist_eq, sub_zero]
    refine h.trans_lt ?_
    have : 17 * (κ / (4 * 17)) = κ / 4 := by ring
    linarith
  -- the limit in this direction is positive
  obtain ⟨ε, hε0, hε1, hε⟩ := hb.lower (v + w)
  have hbelow : ∀ᶠ n in atTop, Real.exp (-((4 + 16 * -Real.log ε) * C + 2 * C)) ≤ keep (T n) (v + w) := by
    filter_upwards [hε, hfac, hsum, hlog (v + w), hTpos (v + w)] with n h1 h2 h3 h4 h5
    obtain ⟨f, -, -, f2, hf⟩ := h2
    have h6 := array_lower (s n).attach f hε0 hε1 hf fun j _ => by rw [(f2 j).1]; exact h1 j j.2
    have e2 : ∑ j ∈ (s n).attach, Real.log ((f j).k 2) = ∑ j ∈ s n, Real.log (keep (b n j) (v + w)) := by
      rw [← sum_attach (s n)]
      exact sum_congr rfl fun j _ => by rw [(f2 j).1]
    rw [e2] at h6
    have h7 := log_keep_gaussian_add (g n) v w
    rw [← Real.le_log_iff_exp_le h5, h4]
    linarith [h3.2]
  have hKpos : 0 < K (v + w) := (Real.exp_pos _).trans_le (ge_of_tendsto (hK (v + w)) hbelow)
  refine ⟨hKpos, tendsto_nhds_unique (hK ((2 : ℝ) • (v + w))) ?_⟩
  have h1 := ((hK (v + w)).pow 4).mul ((Real.continuous_exp.tendsto 0).comp hzero)
  rw [Real.exp_zero, mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [hTpos (v + w), hTpos ((2 : ℝ) • (v + w))] with n h2 h3
  simp only [Function.comp]
  rw [Real.exp_sub, Real.exp_log h3, show 4 * Real.log (keep (T n) (v + w)) =
    ((4 : ℕ) : ℝ) * Real.log (keep (T n) (v + w)) by norm_num, Real.exp_nat_mul, Real.exp_log h2]
  field_simp

end Products

/-! ### The Gaussian identity characterizes Gaussian laws -/

/-- A law on the line with Gaussian tails whose squared characteristic function satisfies
`k(2t) = k(t)⁴` is Gaussian. -/
theorem gaussian_of_identity {σ : Measure ℝ} [IsProbabilityMeasure σ] (hσ : GaussianTails σ)
    (h : ∀ v : StrongDual ℝ ℝ, keep σ ((2 : ℝ) • v) = keep σ v ^ 4) :
    ∃ (m : ℝ) (v : NNReal), σ = gaussianReal m v := by
  obtain ⟨M, hM⟩ : ∃ M : ℂ → ℂ, M = fun z => complexMGF id σ z * complexMGF id σ (-z) := ⟨_, rfl⟩
  have hd : Differentiable ℂ M := by
    rw [hM]; exact hσ.differentiable.mul (hσ.differentiable.comp differentiable_neg)
  have hline : ∀ t : ℝ, M (t * Complex.I) =
      (keep σ (t • ContinuousLinearMap.id ℝ ℝ) : ℝ) := by
    intro t
    have h1 : charFunDual σ (t • ContinuousLinearMap.id ℝ ℝ) = complexMGF id σ (t * Complex.I) := by
      rw [charFunDual_apply, complexMGF]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, id]
      congr 1; push_cast; ring
    have h2 : (starRingEnd ℂ) (charFunDual σ (t • ContinuousLinearMap.id ℝ ℝ)) =
        complexMGF id σ (-(t * Complex.I)) := by
      rw [charFunDual_apply, complexMGF, ← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, id,
        ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      congr 1; push_cast; ring
    rw [hM, keep, Complex.ofReal_pow, ← Complex.mul_conj', h2, h1]
  have hdouble : ∀ z, M (2 * z) = M z ^ 4 := by
    have ha : AnalyticOnNhd ℂ (fun z => M (2 * z) - M z ^ 4) univ :=
      ((hd.comp (differentiable_id.const_mul 2)).sub (hd.pow 4)).differentiableOn.analyticOnNhd
        isOpen_univ
    have hf : ∃ᶠ z in 𝓝[≠] (0 : ℂ), M (2 * z) - M z ^ 4 = 0 := by
      have ht : Tendsto (fun t : ℝ => (t : ℂ) * Complex.I) (𝓝[≠] 0) (𝓝[≠] (0 : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Continuous fun t : ℝ => (t : ℂ) * Complex.I := by fun_prop
          have := this.tendsto 0
          rw [Complex.ofReal_zero, zero_mul] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact mul_ne_zero (by exact_mod_cast ht) Complex.I_ne_zero
      refine ht.frequently (Eventually.frequently (Eventually.of_forall fun t => ?_))
      have h1 := h (t • ContinuousLinearMap.id ℝ ℝ)
      rw [smul_smul] at h1
      rw [← mul_assoc, show (2 : ℂ) * t = ((2 * t : ℝ) : ℂ) by push_cast; ring, hline, hline, h1]
      push_cast; ring
    intro z
    exact sub_eq_zero.1 (ha.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (mem_univ _) hf (mem_univ z))
  refine gaussian_of_zero_free hσ fun z hz => ?_
  have h0 : ∀ n : ℕ, M (z * (1 / 2) ^ n) = 0 := by
    intro n
    induction n with
    | zero => rw [pow_zero, mul_one, hM]; exact mul_eq_zero_of_left hz _
    | succ n ih =>
      have h1 := hdouble (z * (1 / 2) ^ (n + 1))
      rw [show 2 * (z * (1 / 2) ^ (n + 1)) = z * (1 / 2) ^ n by rw [pow_succ]; ring, ih] at h1
      exact pow_eq_zero_iff (by norm_num) |>.1 h1.symm
  have h1 : Tendsto (fun n : ℕ => z * (1 / 2 : ℂ) ^ n) atTop (𝓝 (z * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)).const_mul z
  rw [mul_zero] at h1
  have h2 := (hd.continuous.tendsto 0).comp h1
  have h3 : M 0 = 0 := tendsto_nhds_unique h2 (by
    refine tendsto_const_nhds.congr fun n => ?_
    simp only [Function.comp, h0])
  have h4 : M 0 = 1 := by simp [hM, complexMGF]
  rw [h4] at h3
  exact one_ne_zero h3

/-! ### Probes control the size of a vector -/

section Bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*}

/-- Finitely many probes determine a vector. -/
lemma Sweeps.finite_separating {ℓ : ι → StrongDual ℝ E} (hℓ : Sweeps ℓ) :
    ∃ I : Finset ι, ∀ x, (∀ i ∈ I, ℓ i x = 0) → x = 0 := by
  classical
  let K : Finset ι → Submodule ℝ E := fun I =>
    ⨅ i ∈ I, LinearMap.ker (ℓ i : E →ₗ[ℝ] ℝ)
  have hK : ∀ I x, x ∈ K I ↔ ∀ i ∈ I, ℓ i x = 0 := fun I x => by
    simp only [K, Submodule.mem_iInf, LinearMap.mem_ker]
    exact Iff.rfl
  obtain ⟨I, hI⟩ : ∃ I, ∀ J, Module.finrank ℝ (K I) ≤ Module.finrank ℝ (K J) :=
    ⟨_, fun J => Function.argmin_le (fun I => Module.finrank ℝ (K I)) J⟩
  refine ⟨I, fun x hx => ?_⟩
  by_contra hx0
  obtain ⟨s, t, hst, hr⟩ := hℓ x hx0
  obtain ⟨c, hc, hc0⟩ : ∃ c ∈ Ioo s t, c ≠ 0 := by
    by_cases h0 : (s + t) / 2 = 0
    · exact ⟨(s + 2 * t) / 3, ⟨by linarith, by linarith⟩, by intro h1; linarith⟩
    · exact ⟨(s + t) / 2, ⟨by linarith, by linarith⟩, h0⟩
  obtain ⟨i, hi⟩ := hr hc
  have hlt : K (insert i I) < K I := by
    refine lt_of_le_of_ne (fun y hy => (hK _ _).2 fun j hj =>
      (hK _ _).1 hy j (Finset.mem_insert_of_mem hj)) fun he => ?_
    have h1 : x ∈ K (insert i I) := by rw [he]; exact (hK _ _).2 hx
    exact hc0 (hi.symm.trans ((hK _ _).1 h1 i (Finset.mem_insert_self _ _)))
  exact absurd (Submodule.finrank_lt_finrank_of_lt hlt) (not_lt.2 (hI _))

lemma Sweeps.norm_bound {ℓ : ι → StrongDual ℝ E} (hℓ : Sweeps ℓ) :
    ∃ (I : Finset ι) (C : ℝ), 0 < C ∧ ∀ x, ∀ r : ℝ, 0 ≤ r → (∀ i ∈ I, |ℓ i x| ≤ r) → ‖x‖ ≤ C * r := by
  obtain ⟨I, hI⟩ := hℓ.finite_separating
  let f : E →ₗ[ℝ] (I → ℝ) := LinearMap.pi fun i => (ℓ i : E →ₗ[ℝ] ℝ)
  have hf : LinearMap.ker f = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun x hx => hI x fun i hi => ?_
    exact congrFun hx ⟨i, hi⟩
  obtain ⟨C, hC, h⟩ := f.exists_antilipschitzWith hf
  refine ⟨I, C, by exact_mod_cast hC, fun x r hr hx => ?_⟩
  have h1 := h.le_mul_dist x 0
  rw [dist_zero_right, map_zero, dist_zero_right] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ C.2)
  exact (pi_norm_le_iff_of_nonneg hr).2 fun i => hx i i.2

/-- Laws are tight if their readings by all probes are. -/
lemma Sweeps.tight [MeasurableSpace E] [BorelSpace E] {ℓ : ι → StrongDual ℝ E} (hℓ : Sweeps ℓ)
    {T : ℕ → Measure (E × E)} (h : ∀ i, Tight fun n => (T n).map (reading (ℓ i))) : Tight T := by
  obtain ⟨I, C, hC, hI⟩ := hℓ.norm_bound
  intro ε hε
  choose r hr using fun i => h i (ε / (I.card + 1)) (ENNReal.div_pos hε.ne' (by finiteness))
  have hsum : ∀ i ∈ I, r i ≤ ∑ j ∈ I, |r j| := fun i hi =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |r j|) (fun j _ => abs_nonneg _) hi)
  refine ⟨C * ∑ j ∈ I, |r j|, fun n => ?_⟩
  have hsub : {p : E × E | C * ∑ j ∈ I, |r j| < ‖p‖} ⊆
      ⋃ i ∈ I, reading (ℓ i) ⁻¹' {p | r i < ‖p‖} := by
    intro p hp
    by_contra hcon
    simp only [mem_iUnion, Set.mem_preimage, mem_ofPred_eq, not_exists, not_lt] at hcon
    have h0 : 0 ≤ ∑ j ∈ I, |r j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    have h1 : ∀ i ∈ I, ‖reading (ℓ i) p‖ ≤ ∑ j ∈ I, |r j| := fun i hi => (hcon i hi).trans (hsum i hi)
    have h2 : ‖p‖ ≤ C * ∑ j ∈ I, |r j| := by
      rw [Prod.norm_def]
      refine max_le (hI _ _ h0 fun i hi => ?_) (hI _ _ h0 fun i hi => ?_)
      · exact (norm_fst_le (reading (ℓ i) p)).trans (h1 i hi)
      · exact (norm_snd_le (reading (ℓ i) p)).trans (h1 i hi)
    exact absurd (show C * ∑ j ∈ I, |r j| < ‖p‖ from hp) (not_lt.2 h2)
  calc T n {p | C * ∑ j ∈ I, |r j| < ‖p‖}
      ≤ T n (⋃ i ∈ I, reading (ℓ i) ⁻¹' {p | r i < ‖p‖}) := measure_mono hsub
    _ ≤ ∑ i ∈ I, T n (reading (ℓ i) ⁻¹' {p | r i < ‖p‖}) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ I, ε / (I.card + 1) := Finset.sum_le_sum fun i _ => by
        rw [← Measure.map_apply (by fun_prop) (measurableSet_lt measurable_const measurable_norm)]
        exact hr i n
    _ = I.card * (ε / (I.card + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (I.card + 1) * (ε / (I.card + 1)) := by gcongr; exact le_self_add
    _ ≤ ε := ENNReal.mul_div_le

end Bound

/-! ### Sums of independent modes -/

section Modes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Type*} [MeasurableSpace Ω]

/-- A pair of random vectors `S` which is a convergent sum of independent contributions
`(U_j a_j, V_j a_j)`, each in a fixed direction `a_j`, and of an independent Gaussian vector. Finite
sums and sums without a Gaussian part are included, because contributions and noise can vanish. -/
structure IndependentModes (P : Measure Ω) [IsProbabilityMeasure P] (S : Ω → E × E) where
  noise : Ω → E × E
  direction : ℕ → E
  amplitude : ℕ → Ω → ℝ × ℝ
  measurable_noise : Measurable noise
  measurable_amplitude : ∀ j, Measurable (amplitude j)
  gaussian : IsGaussian (P.map noise)
  independent : iIndepFun
    (fun o : Option ℕ => o.elim noise fun j ω => pairOf (direction j) (amplitude j ω)) P
  tendsto : TendstoInDistribution
    (fun N ω => noise ω + ∑ j ∈ range N, pairOf (direction j) (amplitude j ω)) atTop S
    (fun _ => P) P

namespace IndependentModes

variable {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → E × E} (M : IndependentModes P S)

/-- The noise and the contributions as one family. -/
def part (o : Option ℕ) : Ω → E × E :=
  o.elim M.noise fun j ω => pairOf (M.direction j) (M.amplitude j ω)

lemma measurable_part (o : Option ℕ) : Measurable (M.part o) := by
  cases o with
  | none => exact M.measurable_noise
  | some j => exact (pairOf (M.direction j)).continuous.measurable.comp (M.measurable_amplitude j)

/-- The law of the noise and the first `N` contributions. -/
def partialLaw (N : ℕ) : Measure (E × E) := P.map (∑ o ∈ insertNone (range N), M.part o)

instance (N : ℕ) : IsProbabilityMeasure (M.partialLaw N) :=
  by unfold partialLaw; infer_instance

lemma partialLaw_eq (N : ℕ) : M.partialLaw N =
    P.map fun ω => M.noise ω + ∑ j ∈ range N, pairOf (M.direction j) (M.amplitude j ω) := by
  rw [partialLaw, sum_insertNone]
  congr 1; funext ω
  simp [part]

lemma keep_partialLaw (N : ℕ) (v : StrongDual ℝ (E × E)) : keep (M.partialLaw N) v =
    keep (P.map M.noise) v *
      ∏ j ∈ range N, keep ((P.map (M.amplitude j)).map (pairOf (M.direction j))) v := by
  have h := (M.independent.restrict (insertNone (range N))).charFunDual_map_finsetSum_eq_prod
    (X := M.part) fun o _ => (M.measurable_part o).aemeasurable
  rw [keep, partialLaw, h, Finset.prod_apply, prod_insertNone, norm_mul, mul_pow, norm_prod,
    ← Finset.prod_pow]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  rw [keep, Measure.map_map (by fun_prop) (M.measurable_amplitude j)]
  rfl

lemma partialLaw_conv {N j : ℕ} (hj : j ∈ range N) : ∃ ρ : Measure (E × E),
    IsProbabilityMeasure ρ ∧
      M.partialLaw N = (P.map (M.amplitude j)).map (pairOf (M.direction j)) ∗ ρ := by
  classical
  have hm : some j ∈ insertNone (range N) := by simpa using hj
  have hR : Measurable (∑ o ∈ (insertNone (range N)).erase (some j), M.part o) := by
    rw [show (∑ o ∈ (insertNone (range N)).erase (some j), M.part o) = fun ω =>
      ∑ o ∈ (insertNone (range N)).erase (some j), M.part o ω from funext fun ω => by simp]
    exact Finset.measurable_sum _ fun o _ => M.measurable_part o
  have hind := (M.independent.indepFun_finsetSum_of_notMem (fun o => M.measurable_part o)
    (Finset.notMem_erase (some j) (insertNone (range N)))).symm
  refine ⟨P.map (∑ o ∈ (insertNone (range N)).erase (some j), M.part o), inferInstance, ?_⟩
  rw [partialLaw, ← Finset.add_sum_erase _ _ hm,
    hind.map_add_eq_map_conv_map (M.measurable_part _) hR,
    Measure.map_map (by fun_prop) (M.measurable_amplitude j)]
  rfl

end IndependentModes

/-- A sequence of limits is reached along a diagonal. -/
lemma exists_diagonal {X : Type*} [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
    {x : ℕ → ℕ → X} {y : ℕ → X} {z : X} (h : ∀ n, Tendsto (x n) atTop (𝓝 (y n)))
    (hy : Tendsto y atTop (𝓝 z)) : ∃ N : ℕ → ℕ, Tendsto (fun n => x n (N n)) atTop (𝓝 z) := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  have h1 : ∀ n, ∃ N, dist (x n N) (y n) < 1 / ((n : ℝ) + 1) := fun n =>
    ((Metric.tendsto_nhds.1 (h n)) _ (by positivity)).exists
  choose N hN using h1
  refine ⟨N, ?_⟩
  refine hy.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat)
  rw [dist_comm]; exact (hN n).le

lemma tight_of_tendsto {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {μ : ℕ → ProbabilityMeasure V}
    {μ' : ProbabilityMeasure V} (h : Tendsto μ atTop (𝓝 μ')) :
    Tight fun n => (μ n : Measure V) := by
  have := FiniteDimensional.proper_real V
  rw [tight_iff]
  have h1 : IsCompact (closure (insert μ' (range μ))) := by
    rw [h.isCompact_insert_range.isClosed.closure_eq]; exact h.isCompact_insert_range
  refine (isTightMeasureSet_of_isCompact_closure h1).subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨μ n, mem_insert_of_mem _ ⟨n, rfl⟩, rfl⟩

/-- **Weak limits of sums of independent modes seen by many probes are Gaussian.** For every `n` let
`S n` be a sum of independent contributions, each in a fixed direction, and of an independent
Gaussian vector. The number, directions and laws of the contributions can vary with `n`. Suppose that
the readings of `S n` by the probes `ℓ i` converge in law to one common law `π` for all `i`, and that
the marginals of `π` are Gaussian. If the probes sweep intervals, then `π` is jointly Gaussian. -/
theorem modes_limit_gaussian [Nontrivial E] {ι : Type*} {ℓ : ι → StrongDual ℝ E} (hℓ : Sweeps ℓ)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {S : ∀ n, Ω n → E × E} (M : ∀ n, IndependentModes (P n) (S n))
    {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π] (h1 : IsGaussian (π.map Prod.fst))
    (h2 : IsGaussian (π.map Prod.snd))
    (hlim : ∀ i, TendstoInDistribution (fun n ω => reading (ℓ i) (S n ω)) atTop id P π) :
    IsGaussian π := by
  have hSm : ∀ n, AEMeasurable (S n) (P n) := fun n => (M n).tendsto.aemeasurable_limit
  have hread : ∀ i, Tendsto (fun n => law (((P n).map (S n)).map (reading (ℓ i)))) atTop
      (𝓝 (law π)) := fun i => by
    have h3 := (hlim i).tendsto
    have e1 : (⟨π.map id, inferInstance⟩ : ProbabilityMeasure (ℝ × ℝ)) = law π :=
      Subtype.ext Measure.map_id
    rw [e1] at h3
    refine h3.congr fun n => Subtype.ext ?_
    exact (AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hSm n)).symm
  -- a convergent subsequence of the full laws
  have ht : Tight fun n => (P n).map (S n) := hℓ.tight fun i => tight_of_tendsto (hread i)
  obtain ⟨T', ψ, hψ, hT'⟩ := ht.subseq
  -- finite sums with the same limit
  obtain ⟨N, hN⟩ := exists_diagonal (x := fun n N => law ((M (ψ n)).partialLaw N))
    (y := fun n => law ((P (ψ n)).map (S (ψ n)))) (fun n =>
      (M (ψ n)).tendsto.tendsto.congr fun N => Subtype.ext ((M (ψ n)).partialLaw_eq N).symm) hT'
  obtain ⟨T, hTdef⟩ : ∃ T : ℕ → Measure (E × E), T = fun n => (M (ψ n)).partialLaw (N n) := ⟨_, rfl⟩
  have hTp : ∀ n, IsProbabilityMeasure (T n) := fun n => by rw [hTdef]; infer_instance
  have hTt : Tight T := by
    have := tight_of_tendsto hN
    rw [hTdef]; exact this
  have hTk : ∀ v, Tendsto (fun n => keep (T n) v) atTop (𝓝 (keep (T' : Measure (E × E)) v)) := by
    intro v
    rw [hTdef]
    exact ((tendsto_charFunDual hN v).norm).pow 2
  have hcommon : CommonReading ℓ (T' : Measure (E × E)) π := by
    refine ⟨fun i => ?_, h1, h2⟩
    have h3 := ((ProbabilityMeasure.continuous_map (reading (ℓ i)).continuous).tendsto T').comp hT'
    have h4 := (hread i).comp hψ.tendsto_atTop
    have h5 : Tendsto (fun n => law (((P (ψ n)).map (S (ψ n))).map (reading (ℓ i)))) atTop
        (𝓝 (law ((T' : Measure (E × E)).map (reading (ℓ i))))) := h3
    exact congrArg (fun m : ProbabilityMeasure (ℝ × ℝ) => (m : Measure (ℝ × ℝ)))
      (tendsto_nhds_unique h5 h4)
  -- the factors
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℕ → Measure (E × E), b = fun n j =>
      ((P (ψ n)).map ((M (ψ n)).amplitude j)).map (pairOf ((M (ψ n)).direction j)) := ⟨_, rfl⟩
  have hbp : ∀ n j, IsProbabilityMeasure (b n j) := fun n j => by rw [hb]; infer_instance
  have hfac : GaussianFactors (fun n => range (N n)) b := by
    intro n j hn hj
    choose ρ hρ hdec using fun k => (M (ψ (n k))).partialLaw_conv (hj k)
    have := factor_limit hℓ (T := fun k => T (n k)) (hTt.comp n)
      (fun v => (hTk v).comp hn.tendsto_atTop) hcommon
      (fun k => (M (ψ (n k))).direction (j k))
      (fun k => (P (ψ (n k))).map ((M (ψ (n k))).amplitude (j k))) ρ
      (fun k => by rw [hTdef]; exact hdec k)
    rw [hb]; exact this
  have hg : ∀ n, IsGaussian ((P (ψ n)).map (M (ψ n)).noise) := fun n => (M (ψ n)).gaussian
  -- the Gaussian identity for each reading
  obtain ⟨i⟩ : Nonempty ι := by
    obtain ⟨a, ha⟩ := exists_ne (0 : E)
    obtain ⟨s, t, hst, hr⟩ := hℓ a ha
    obtain ⟨i, -⟩ := hr (show (s + t) / 2 ∈ Ioo s t from ⟨by linarith, by linarith⟩)
    exact ⟨i⟩
  have hkeep : ∀ w : StrongDual ℝ (ℝ × ℝ), keep (T' : Measure (E × E)) (w ∘L reading (ℓ i)) =
      keep π w := fun w => by
    rw [← hcommon.law i, keep, keep, charFunDual_map]
  have hfst : ∀ c : ℝ, 0 < keep π (c • ContinuousLinearMap.fst ℝ ℝ ℝ) ∧
      keep π ((2 : ℝ) • c • ContinuousLinearMap.fst ℝ ℝ ℝ) =
        keep π (c • ContinuousLinearMap.fst ℝ ℝ ℝ) ^ 4 := by
    have e : ∀ c : ℝ, keep π (c • ContinuousLinearMap.fst ℝ ℝ ℝ) =
        keep (π.map Prod.fst) (c • ContinuousLinearMap.id ℝ ℝ) := fun c => by
      have h3 := charFunDual_map (μ := π) (ContinuousLinearMap.fst ℝ ℝ ℝ)
        (c • ContinuousLinearMap.id ℝ ℝ)
      rw [ContinuousLinearMap.coe_fst'] at h3
      rw [keep, keep, h3]; rfl
    refine fun c => ⟨by rw [e]; exact keep_gaussian_pos _ _, ?_⟩
    rw [smul_smul, e, e, ← smul_smul, keep_gaussian_double]
  have hsnd : ∀ c : ℝ, 0 < keep π (c • ContinuousLinearMap.snd ℝ ℝ ℝ) ∧
      keep π ((2 : ℝ) • c • ContinuousLinearMap.snd ℝ ℝ ℝ) =
        keep π (c • ContinuousLinearMap.snd ℝ ℝ ℝ) ^ 4 := by
    have e : ∀ c : ℝ, keep π (c • ContinuousLinearMap.snd ℝ ℝ ℝ) =
        keep (π.map Prod.snd) (c • ContinuousLinearMap.id ℝ ℝ) := fun c => by
      have h3 := charFunDual_map (μ := π) (ContinuousLinearMap.snd ℝ ℝ ℝ)
        (c • ContinuousLinearMap.id ℝ ℝ)
      rw [ContinuousLinearMap.coe_snd'] at h3
      rw [keep, keep, h3]; rfl
    refine fun c => ⟨by rw [e]; exact keep_gaussian_pos _ _, ?_⟩
    rw [smul_smul, e, e, ← smul_smul, keep_gaussian_double]
  have hid : ∀ w : StrongDual ℝ (ℝ × ℝ), keep π ((2 : ℝ) • w) = keep π w ^ 4 := by
    intro w
    have hw : w = w (1, 0) • ContinuousLinearMap.fst ℝ ℝ ℝ + w (0, 1) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
      ContinuousLinearMap.ext fun p => dual_apply w p
    obtain ⟨f0, f1⟩ := hfst (w (1, 0))
    obtain ⟨s0, s1⟩ := hsnd (w (0, 1))
    have h3 := gaussian_identity_add hfac (fun n => (P (ψ n)).map (M (ψ n)).noise) (T := T)
      (fun n v => by rw [hTdef, hb]; exact (M (ψ n)).keep_partialLaw (N n) v)
      (K := fun v => keep (T' : Measure (E × E)) v) hTk
      (v := (w (1, 0) • ContinuousLinearMap.fst ℝ ℝ ℝ) ∘L reading (ℓ i))
      (w := (w (0, 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) ∘L reading (ℓ i))
      (by rw [hkeep]; exact f0) (by rw [hkeep]; exact s0)
      (by rw [← ContinuousLinearMap.smul_comp, hkeep, hkeep]; exact f1)
      (by rw [← ContinuousLinearMap.smul_comp, hkeep, hkeep]; exact s1)
    have h4 := h3.2
    rw [← ContinuousLinearMap.add_comp, ← hw, ← ContinuousLinearMap.smul_comp, hkeep, hkeep] at h4
    exact h4
  -- conclusion
  refine isGaussian_of_map_eq_gaussianReal fun L => gaussian_of_identity ?_ fun v => ?_
  · have g1 : GaussianTails (π.map Prod.fst) := by
      rw [h1.eq_gaussianReal]; exact gaussianTails_gaussianReal _ _
    have g2 : GaussianTails (π.map Prod.snd) := by
      rw [h2.eq_gaussianReal]; exact gaussianTails_gaussianReal _ _
    have := g1.combination g2 (L (1, 0)) (L (0, 1))
    rwa [show (fun p : ℝ × ℝ => L (1, 0) * p.1 + L (0, 1) * p.2) = L from
      funext fun p => (dual_apply L p).symm] at this
  · have h3 := hid (v ∘L L)
    rw [← ContinuousLinearMap.smul_comp] at h3
    simpa only [keep, charFunDual_map] using h3

end Modes

end Kpz.ModeExclusion
