import Kpz.Singlet.Gauss.DepthCLT
import Kpz.Singlet.Gauss.WalkMoments
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The central limit theorem for the depth difference

`pairLaw t f` is the law of `f(w, w')` when the pair of words `(w, w')` of the open Temperley–Lieb
chain is distributed according to the two-measurement law `p_t`. For cuts `N(t)` between two constant
multiples of `t`, the law of `(|x'_N| - |x_N|)/√t` converges weakly to the centred Gaussian law with
variance `d_B` (`tendsto_depthLaw`), and all absolute moments converge (`tendsto_depth_moment`).

The passage from weak convergence to moments is `tendsto_integral_of_sq_bound`: if `μ_t → μ` weakly and
the integrals of `F²` stay bounded, then `∫ F dμ_t → ∫ F dμ` for continuous `F ≥ 0`.
-/

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory Kpz.TraceState
open scoped NNReal ENNReal

namespace Kpz.Singlet

/-! ### Weak convergence and moments -/

section Moments

/-- Weak convergence with bounded second moments of `F` gives convergence of the integrals of `F`. -/
theorem tendsto_integral_of_sq_bound {ι : Type*} {l : Filter ι} {μ : ι → ProbabilityMeasure ℝ}
    {ν : ProbabilityMeasure ℝ} (h : Tendsto μ l (𝓝 ν)) {F : ℝ → ℝ} (hF : Continuous F) (hF0 : ∀ x, 0 ≤ F x)
    {C : ℝ} (hC : ∀ᶠ i in l, Integrable (fun x => F x ^ 2) (μ i : Measure ℝ) ∧ ∫ x, F x ^ 2 ∂(μ i : Measure ℝ) ≤ C)
    (hν : Integrable (fun x => F x ^ 2) (ν : Measure ℝ)) :
    Tendsto (fun i => ∫ x, F x ∂(μ i : Measure ℝ)) l (𝓝 (∫ x, F x ∂(ν : Measure ℝ))) := by
  -- truncation at the level `R`
  have key : ∀ (m : ProbabilityMeasure ℝ), Integrable (fun x => F x ^ 2) (m : Measure ℝ) → ∀ R : ℝ, 0 < R →
      |∫ x, F x ∂(m : Measure ℝ) - ∫ x, min (F x) R ∂(m : Measure ℝ)| ≤ (∫ x, F x ^ 2 ∂(m : Measure ℝ)) / R := by
    intro m hm R hR
    have h1 : Integrable F (m : Measure ℝ) := by
      refine ((integrable_const (1 : ℝ)).add hm).mono' hF.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (hF0 x)]
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (F x - 1), hF0 x]
    have h2 : Integrable (fun x => min (F x) R) (m : Measure ℝ) := by
      refine h1.mono' (hF.min continuous_const).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (le_min (hF0 x) hR.le)]; exact min_le_left _ _
    rw [← integral_sub h1 h2, abs_of_nonneg (integral_nonneg fun x => sub_nonneg.2 (min_le_left _ _)),
      ← integral_div]
    refine integral_mono (h1.sub h2) (hm.div_const R) fun x => ?_
    rw [le_div_iff₀ hR]
    rcases le_total (F x) R with h3 | h3
    · rw [min_eq_left h3, sub_self, zero_mul]; positivity
    · rw [min_eq_right h3]; nlinarith [hF0 x]
  obtain ⟨D, hD⟩ : ∃ D, D = max (max C 0) (∫ x, F x ^ 2 ∂(ν : Measure ℝ)) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hDC : C ≤ D := by rw [hD]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hDν : ∫ x, F x ^ 2 ∂(ν : Measure ℝ) ≤ D := by rw [hD]; exact le_max_right _ _
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, hR⟩ : ∃ R, R = 4 * (D + 1) / ε := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; positivity
  have hDR : D / R < ε / 3 := by
    rw [hR, div_lt_iff₀ (by positivity)]
    have : ε / 3 * (4 * (D + 1) / ε) = 4 / 3 * (D + 1) := by field_simp
    rw [this]; linarith
  let g : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min (F x) R)
    (hF.min continuous_const) R fun x => by
      rw [Real.norm_of_nonneg (le_min (hF0 x) hR0.le)]; exact min_le_right _ _
  have hg := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h) g
  filter_upwards [hC, Metric.tendsto_nhds.1 hg (ε / 3) (by positivity)] with i hi hgi
  have a1 := (key (μ i) hi.1 R hR0).trans (div_le_div_of_nonneg_right (hi.2.trans hDC) hR0.le)
  have a2 := (key ν hν R hR0).trans (div_le_div_of_nonneg_right hDν hR0.le)
  rw [Real.dist_eq] at hgi ⊢
  have a3 : |∫ x, min (F x) R ∂(μ i : Measure ℝ) - ∫ x, min (F x) R ∂(ν : Measure ℝ)| < ε / 3 := hgi
  rw [abs_le] at a1 a2
  rw [abs_lt] at a3 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

/-- `E|G|^s = 2^{s/2} Γ((s+1)/2)/√π` for a standard Gaussian. -/
theorem integral_abs_rpow_gaussianReal_one {s : ℝ} (hs : -1 < s) :
    ∫ x, |x| ^ s ∂(gaussianReal 0 1) = 2 ^ (s / 2) * Real.Gamma ((s + 1) / 2) / √Real.pi := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have e : ∀ x : ℝ, gaussianPDFReal 0 1 x • |x| ^ s =
      (√(2 * Real.pi))⁻¹ * (|x| ^ s * Real.exp (-(1 / 2) * |x| ^ (2 : ℝ))) := by
    intro x
    rw [gaussianPDFReal, smul_eq_mul, Real.rpow_two, sq_abs]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    ring_nf
  simp only [e]
  rw [integral_const_mul, integral_comp_abs (f := fun x : ℝ => x ^ s * Real.exp (-(1 / 2) * x ^ (2 : ℝ))),
    integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := s) (b := 1 / 2) (by norm_num) hs (by norm_num)]
  have hp := Real.pi_pos
  have h1 : (1 / 2 : ℝ) ^ (-(s + 1) / 2) = 2 ^ (s / 2) * √2 := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), Real.sqrt_eq_rpow,
      ← Real.rpow_add (by norm_num)]
    congr 1; ring
  rw [h1, Real.sqrt_mul (by norm_num)]
  have h3 : 0 < √Real.pi := Real.sqrt_pos.2 hp
  have h4 : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  field_simp

/-- `E|G| = √(2/π)` for a standard Gaussian. -/
theorem integral_abs_gaussianReal : ∫ x, |x| ∂(gaussianReal 0 1) = √(2 / Real.pi) := by
  have h := integral_abs_rpow_gaussianReal_one (s := 1) (by norm_num)
  simp only [Real.rpow_one] at h
  rw [h, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.Gamma_one, mul_one, ← Real.sqrt_eq_rpow,
    Real.sqrt_div (by norm_num)]

/-- `E G² = 1`. -/
theorem integral_abs_rpow_two_gaussianReal : ∫ x, |x| ^ (2 : ℝ) ∂(gaussianReal 0 1) = 1 := by
  rw [integral_abs_rpow_gaussianReal_one (by norm_num), show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  have h3 : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  field_simp

/-- `E G⁴ = 3`. -/
theorem integral_abs_rpow_four_gaussianReal : ∫ x, |x| ^ (4 : ℝ) ∂(gaussianReal 0 1) = 3 := by
  rw [integral_abs_rpow_gaussianReal_one (by norm_num), show ((4 : ℝ) + 1) / 2 = 1 / 2 + 1 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
    show (4 : ℝ) / 2 = 2 by norm_num, Real.rpow_two]
  have h3 : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  field_simp
  norm_num

/-- A centred Gaussian law is the image of the standard one under the multiplication by the standard deviation. -/
theorem gaussianReal_toNNReal_eq_map {σ : ℝ} (hσ : 0 ≤ σ) :
    gaussianReal 0 σ.toNNReal = (gaussianReal 0 1).map (fun x => √σ * x) := by
  have h1 := gaussianReal_map_const_mul (μ := 0) (v := 1) (√σ)
  rw [h1, mul_zero, mul_one]
  congr 1
  exact NNReal.eq ((Real.coe_toNNReal σ hσ).trans (Real.sq_sqrt hσ).symm)

/-- Absolute moments of a centred Gaussian law scale with the standard deviation. -/
theorem integral_abs_rpow_gaussianReal {σ s : ℝ} (hσ : 0 ≤ σ) :
    ∫ x, |x| ^ s ∂(gaussianReal 0 σ.toNNReal) = σ ^ (s / 2) * ∫ x, |x| ^ s ∂(gaussianReal 0 1) := by
  have hm : Measurable fun x : ℝ => |x| ^ s := by fun_prop
  rw [gaussianReal_toNNReal_eq_map hσ, integral_map (by fun_prop) hm.aestronglyMeasurable, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg σ), Real.mul_rpow (Real.sqrt_nonneg σ) (abs_nonneg x),
    Real.sqrt_eq_rpow, ← Real.rpow_mul hσ]
  congr 2; ring

end Moments

/-! ### The two-measurement law -/

section PairLaw

variable {d L : ℕ} [NeZero d]

/-- The law of `f(w, w')` under the two-measurement law `p_t` of the open Temperley–Lieb chain. -/
def pairLaw (t : ℝ) (f : Config d L → Config d L → ℝ) : Measure ℝ :=
  ∑ w, ∑ w', ENNReal.ofReal (tw (tlH d L) t w w' / (d : ℝ) ^ L) • Measure.dirac (f w w')

omit [NeZero d] in
lemma integrable_pairLaw {E : Type*} [NormedAddCommGroup E] (t : ℝ) (f : Config d L → Config d L → ℝ)
    {F : ℝ → E} (hF : StronglyMeasurable F) : Integrable F (pairLaw t f) := by
  unfold pairLaw
  refine integrable_finsetSum_measure.2 fun w _ => integrable_finsetSum_measure.2 fun w' _ => ?_
  exact (integrable_dirac' hF (by simp)).smul_measure ENNReal.ofReal_ne_top

omit [NeZero d] in
lemma integral_pairLaw_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (t : ℝ)
    (f : Config d L → Config d L → ℝ) {F : ℝ → E} (hF : StronglyMeasurable F) :
    ∫ x, F x ∂(pairLaw t f) = ∑ w, ∑ w', (tw (tlH d L) t w w' / (d : ℝ) ^ L) • F (f w w') := by
  have hi : ∀ w w' : Config d L, Integrable F
      (ENNReal.ofReal (tw (tlH d L) t w w' / (d : ℝ) ^ L) • Measure.dirac (f w w')) := fun w w' =>
    (integrable_dirac' hF (by simp)).smul_measure ENNReal.ofReal_ne_top
  unfold pairLaw
  rw [integral_finsetSum_measure fun w _ => integrable_finsetSum_measure.2 fun w' _ => hi w w']
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [integral_finsetSum_measure fun w' _ => hi w w']
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [integral_smul_measure, integral_dirac' _ _ hF,
    ENNReal.toReal_ofReal (div_nonneg (tw_nonneg _ _ _ _) (by positivity))]

/-- Integrals with respect to the law are averages over pairs of words. -/
lemma integral_pairLaw (t : ℝ) (f : Config d L → Config d L → ℝ) {F : ℝ → ℝ} (hF : Measurable F) :
    ∫ x, F x ∂(pairLaw t f) = pairAvg t fun w w' => F (f w w') := by
  rw [integral_pairLaw_smul t f hF.stronglyMeasurable, pairAvg, Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [smul_eq_mul]; ring

instance isProbabilityMeasure_pairLaw (t : ℝ) (f : Config d L → Config d L → ℝ) :
    IsProbabilityMeasure (pairLaw t f) := by
  have hf : IsFiniteMeasure (pairLaw t f) := by
    constructor
    unfold pairLaw
    simp only [sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.sum_lt_top.2 fun w _ => ENNReal.sum_lt_top.2 fun w' _ => ENNReal.ofReal_lt_top
  have h := integral_pairLaw t f (F := fun _ => 1) measurable_const
  rw [integral_const, smul_eq_mul, mul_one, pairAvg_fst t fun _ => (1 : ℝ),
    avg_const (Nat.pos_of_ne_zero (NeZero.ne d))] at h
  constructor
  rw [measureReal_def] at h
  rw [← ENNReal.ofReal_toReal (measure_ne_top (pairLaw t f) Set.univ), h, ENNReal.ofReal_one]

/-- The depth difference at the cut `n` on the open chain of `2n` sites, on the scale `√t`. -/
def depthDiff (n : ℕ) (t : ℝ) (w w' : Config d (2 * n)) : ℝ := ((dep w' n : ℝ) - dep w n) / √t

omit [NeZero d] in
/-- The exponential of a real diagonal operator. -/
lemma expI_dg (f : Config d L → ℝ) (s : ℝ) : expI (dg f) s = dexp fun w => s * f w := by
  unfold expI dg dexp
  rw [← Matrix.diagonal_smul, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext w
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  push_cast; ring

omit [NeZero d] in
/-- The Heisenberg evolution commutes with the exponential. -/
lemma expI_evo (H A : Op d L) (t s : ℝ) : expI (evo H t A) s = evo H t (expI A s) := by
  let U : (Op d L)ˣ := ⟨expI H t, expI H (-t), expI_mul_neg H t, expI_neg_mul H t⟩
  have e : s • (Complex.I • evo H t A) =
      (U : Op d L) * (s • (Complex.I • A)) * ((U⁻¹ : (Op d L)ˣ) : Op d L) := by
    simp only [U, Units.inv_mk, evo, Matrix.mul_smul, Matrix.smul_mul]
  conv_lhs => rw [expI]
  rw [e, Matrix.exp_units_conj]
  rfl

omit [NeZero d] in
lemma depA_eq_dg (n : ℕ) (t : ℝ) :
    (depA n t : Op d (2 * n)) = dg fun w => (√t)⁻¹ * ((dep w n : ℝ) - vel d * n) := by
  unfold depA depO dg
  ext w w'
  rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply]
  by_cases h : w = w'
  · subst h
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, smul_eq_mul]
    push_cast; ring
  · simp only [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h, smul_eq_mul]
    ring

/-- The characteristic function of the depth difference as a trace. -/
lemma charFun_depthLaw (n : ℕ) (t θ : ℝ) :
    charFun (pairLaw t (depthDiff (d := d) n t)) θ =
      TraceState.tau (expI (depA n t : Op d (2 * n)) (-θ) * expI (evo (tlH d (2 * n)) t (depA n t)) θ) := by
  obtain ⟨a, ha⟩ : ∃ a : Config d (2 * n) → ℝ, a = fun w => θ * ((√t)⁻¹ * ((dep w n : ℝ) - vel d * n)) :=
    ⟨_, rfl⟩
  have h1 : expI (depA n t : Op d (2 * n)) θ = dexp a := by rw [depA_eq_dg, expI_dg, ha]
  have h2 : expI (depA n t : Op d (2 * n)) (-θ) = dexp fun w => -a w := by
    rw [depA_eq_dg, expI_dg, ha]; congr 1; funext w; ring
  have h3 := pairE_eq_tau a (tlH_conjTranspose (d := d) (L := 2 * n)) t
  rw [conj_expI] at h3
  rw [expI_evo, h1, h2, evo, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← h3, charFun_apply_real,
    integral_pairLaw_smul t _ (by fun_prop : Continuous fun x : ℝ => Complex.exp (θ * x * Complex.I)).stronglyMeasurable,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [Complex.real_smul, ha]
  unfold depthDiff
  have e : (θ : ℂ) * ((((dep w' n : ℝ) - dep w n) / √t : ℝ) : ℂ) * Complex.I =
      Complex.I * (((θ * ((√t)⁻¹ * ((dep w' n : ℝ) - vel d * n)) : ℝ) : ℂ) -
        ((θ * ((√t)⁻¹ * ((dep w n : ℝ) - vel d * n)) : ℝ) : ℂ)) := by
    push_cast; ring
  rw [e]
  push_cast
  ring

/-- The law of the depth difference on the scale `√t`, as a probability measure. -/
def depthLaw (n : ℕ) (t : ℝ) : ProbabilityMeasure ℝ := ⟨pairLaw t (depthDiff (d := d) n t), inferInstance⟩

/-- The limit law: the centred Gaussian law with variance `d_B`. -/
def depthGauss (hd : 3 ≤ d) : ProbabilityMeasure ℝ := ⟨gaussianReal 0 (dB hd).toNNReal, inferInstance⟩

lemma dB_nonneg (hd : 3 ≤ d) : 0 ≤ dB hd := integral_nonneg fun w => abs_nonneg w

/-- **Central limit theorem for the depth difference** (thm:depth-clt). On the open chains of `2N(t)` sites
with the cut `N(t)` between two constant multiples of `t`, the law of `(|x'_N| - |x_N|)/√t` under the
two-measurement law converges weakly to the centred Gaussian law with variance `d_B`. -/
theorem tendsto_depthLaw (hd : 3 ≤ d) {A : ℝ} (N : ℝ → ℕ)
    (hN : ∀ᶠ t in atTop, depthRate d * t ≤ N t ∧ (N t : ℝ) ≤ A * t) :
    Tendsto (fun t => depthLaw (d := d) (N t) t) atTop (𝓝 (depthGauss hd)) := by
  refine tendsto_of_seq_tendsto fun x hx => ?_
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro θ
  have h := (tendsto_depth_trace hd N hN θ).comp hx
  refine Tendsto.congr' (Eventually.of_forall fun n => (charFun_depthLaw (d := d) (N (x n)) (x n) θ).symm) ?_
  have e : charFun ((depthGauss hd : ProbabilityMeasure ℝ) : Measure ℝ) θ =
      ((Real.exp (-(θ ^ 2 * dB hd / 2)) : ℝ) : ℂ) := by
    change charFun (gaussianReal 0 (dB hd).toNNReal) θ = _
    rw [charFun_gaussianReal, Real.coe_toNNReal _ (dB_nonneg hd)]
    push_cast
    ring_nf
  rw [e]
  exact h

/-- **Moments of the depth difference** (thm:depth-clt): `E |𝔑_t|^s / t^{s/2} → d_B^{s/2} E |G|^s` for every
`s > 0`, with a standard Gaussian `G`. -/
theorem tendsto_depth_moment (hd : 3 ≤ d) {A : ℝ} (N : ℝ → ℕ)
    (hN : ∀ᶠ t in atTop, depthRate d * t ≤ N t ∧ (N t : ℝ) ≤ A * t) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun t => pairAvg t (fun w w' : Config d (2 * N t) => |(dep w' (N t) : ℝ) - dep w (N t)| ^ s) /
        t ^ (s / 2)) atTop (𝓝 (dB hd ^ (s / 2) * ∫ x, |x| ^ s ∂(gaussianReal 0 1))) := by
  have hA : 0 ≤ A := by
    obtain ⟨t, ht, ht1⟩ := (hN.and (eventually_gt_atTop (0 : ℝ))).exists
    have h1 := (mul_pos (depthRate_pos (d := d)) ht1).le.trans (ht.1.trans ht.2)
    exact nonneg_of_mul_nonneg_left h1 ht1
  have hF : Continuous fun x : ℝ => |x| ^ s := continuous_abs.rpow_const fun x => Or.inr hs.le
  have hsq : ∀ x : ℝ, (|x| ^ s) ^ 2 = |x| ^ (2 * s) := fun x => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]; congr 1; push_cast; ring
  have hF2 : Continuous fun x : ℝ => |x| ^ (2 * s) := continuous_abs.rpow_const fun x => Or.inr (by positivity)
  obtain ⟨C, hC0, hC⟩ := pairAvg_depDiff_rpow_le (d := d) (by omega) (s := 2 * s) (by positivity)
  have h := tendsto_integral_of_sq_bound (tendsto_depthLaw hd N hN) hF (fun x => by positivity)
    (C := C * (A + 1) ^ s) ?_ ?_
  · simp only [depthLaw, depthGauss, ProbabilityMeasure.coe_mk] at h
    rw [integral_abs_rpow_gaussianReal (dB_nonneg hd)] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [integral_pairLaw t _ hF.measurable, div_eq_inv_mul, ← pairAvg_mul_left]
    congr 1; funext w w'
    unfold depthDiff
    rw [abs_div, abs_of_pos (Real.sqrt_pos.2 ht), Real.div_rpow (abs_nonneg _) (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le, div_eq_inv_mul]
    congr 3; ring
  · filter_upwards [hN, eventually_ge_atTop (1 : ℝ)] with t hNt ht1
    have ht0 : 0 < t := by linarith
    simp only [hsq, depthLaw, ProbabilityMeasure.coe_mk]
    refine ⟨integrable_pairLaw t _ hF2.stronglyMeasurable, ?_⟩
    rw [integral_pairLaw t _ hF2.measurable]
    have e : (fun w w' : Config d (2 * N t) => |depthDiff (N t) t w w'| ^ (2 * s)) =
        fun w w' => (t ^ s)⁻¹ * |(dep w' (N t) : ℝ) - dep w (N t)| ^ (2 * s) := by
      funext w w'
      unfold depthDiff
      rw [abs_div, abs_of_pos (Real.sqrt_pos.2 ht0), Real.div_rpow (abs_nonneg _) (Real.sqrt_nonneg _),
        Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le, div_eq_inv_mul]
      congr 3; ring
    rw [e, pairAvg_mul_left]
    have h1 := hC (2 * N t) t (N t) (by omega)
    rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at h1
    have h2 : ((N t : ℝ) + 1) ^ s ≤ ((A + 1) * t) ^ s :=
      Real.rpow_le_rpow (by positivity) (by linarith [hNt.2]) hs.le
    rw [Real.mul_rpow (by positivity) ht0.le] at h2
    have h3 : 0 < t ^ s := Real.rpow_pos_of_pos ht0 s
    calc _ ≤ (t ^ s)⁻¹ * (C * ((A + 1) ^ s * t ^ s)) := by
          refine mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hC0)) (by positivity)
      _ = C * (A + 1) ^ s := by field_simp
  · simp only [hsq, depthGauss, ProbabilityMeasure.coe_mk]
    have h1 := (memLp_id_gaussianReal' (μ := 0) (v := (dB hd).toNNReal) (ENNReal.ofReal (2 * s))
      ENNReal.ofReal_ne_top).integrable_norm_rpow (by simpa using hs) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (by positivity)] at h1
    exact h1

end PairLaw

end Kpz.Singlet
