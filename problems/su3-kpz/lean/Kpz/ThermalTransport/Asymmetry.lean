import Kpz.ThermalTransport.CurrentVariance

/-!
# The odd part of the current spectrum

The variance of the integrated current is the even part of the change of the charge spectrum. The
odd part is the integral of the current spectrum against `2(ωt - sin ωt)/ω²`, which is called the
asymmetry here. It vanishes when the dynamics is symmetric under reflections. In general it is
estimated through the pair form, the mean square of `(1 - e^{isω}) + i(1 - e^{iuω})` divided by
`ω²`. The pair form of the times `t/2` and `t` determines the difference between twice the asymmetry
at the time `t/2` and the asymmetry at the time `t`, which is called the doubling defect. If this
defect is at most `t^ν` with `ν > 1`, then so is the asymmetry, up to a constant (`growth_of_doubling`).
-/

noncomputable section

open Real MeasureTheory Set Filter Kpz.Setting
open scoped Topology InnerProductSpace ComplexConjugate

namespace Kpz.ThermalTransport

/-- The kernel `2(ωt - sin ωt)/ω²`, written as a time integral. -/
def oddKernel (t ω : ℝ) : ℝ := ∫ s in (0:ℝ)..t, 2*(t-s)*sin (ω*s)

lemma oddKernel_mul (t ω : ℝ) : ω^2*oddKernel t ω = 2*(ω*t - sin (ω*t)) := by
  have hd (s : ℝ) : HasDerivAt (fun s => -(2*(t-s)*(ω*cos (ω*s))) - 2*sin (ω*s))
      (ω^2*(2*(t-s)*sin (ω*s))) s := by
    have h₁ : HasDerivAt (fun s => ω*s) ω s := by simpa using (hasDerivAt_id s).const_mul ω
    have h₂ : HasDerivAt (fun s => 2*(t-s)) (-2) s := by
      have := ((hasDerivAt_id s).const_sub t).const_mul 2
      simpa using this
    refine ((h₂.mul (h₁.cos.const_mul ω)).neg.sub (h₁.sin.const_mul 2)).congr_deriv ?_
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s (_ : s ∈ uIcc 0 t) => hd s)
    ((by fun_prop : Continuous fun s => ω^2*(2*(t-s)*sin (ω*s))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at h
  rw [oddKernel,h]
  simp only [sub_self,mul_zero,zero_mul,sin_zero,cos_zero]
  ring

@[simp] lemma oddKernel_zero (t : ℝ) : oddKernel t 0 = 0 := by simp [oddKernel]

@[simp] lemma oddKernel_start (ω : ℝ) : oddKernel 0 ω = 0 := by simp [oddKernel]

lemma oddKernel_neg (t ω : ℝ) : oddKernel t (-ω) = -oddKernel t ω := by
  unfold oddKernel
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [neg_mul,sin_neg,mul_neg]

lemma oddKernel_bound {t : ℝ} (ht : 0 ≤ t) (ω : ℝ) : |oddKernel t ω| ≤ t^2 := by
  have h₁ : ∫ s in (0:ℝ)..t, 2*(t-s) = t^2 := by
    have h := fejer_zero t
    unfold fejer at h
    simpa only [zero_mul,cos_zero,mul_one] using h
  rw [← h₁,oddKernel,← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le ht ?_
    ((by fun_prop : Continuous fun s => 2*(t-s)).intervalIntegrable _ _)
  refine ae_of_all _ fun s hs => ?_
  have h₂ : 0 ≤ 2*(t-s) := by linarith [hs.2]
  rw [norm_mul,Real.norm_of_nonneg h₂,Real.norm_eq_abs]
  exact mul_le_of_le_one_right h₂ (abs_sin_le_one _)

lemma oddKernel_time (t ω : ℝ) : oddKernel (-t) ω = -oddKernel t ω := by
  rcases eq_or_ne ω 0 with rfl | hω
  · simp [oddKernel]
  · refine mul_left_cancel₀ (pow_ne_zero 2 hω) ?_
    rw [mul_neg,oddKernel_mul,oddKernel_mul,mul_neg,sin_neg]
    ring

lemma oddKernel_norm (t ω : ℝ) : |oddKernel t ω| ≤ t^2 := by
  rcases le_total 0 t with ht | ht
  · exact oddKernel_bound ht ω
  · have h := oddKernel_bound (neg_nonneg.mpr ht) ω
    rwa [oddKernel_time,abs_neg,neg_sq] at h

lemma oddKernel_continuous (t : ℝ) : Continuous (oddKernel t) := by
  unfold oddKernel
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _

/-- The kernel of the pair form. -/
def pairKernel (s u ω : ℝ) : ℝ :=
  fejer s ω + fejer u ω + oddKernel s ω - oddKernel u ω + oddKernel (u-s) ω

/-- The pair form is the square of a combination of two increments with an imaginary
coefficient. -/
lemma pairKernel_mul (s u ω : ℝ) : ω^2*pairKernel s u ω =
    (1 - cos (ω*s) + sin (ω*u))^2 + (1 - cos (ω*u) - sin (ω*s))^2 := by
  have h₁ := fejer_mul s ω
  have h₂ := fejer_mul u ω
  have h₃ := oddKernel_mul s ω
  have h₄ := oddKernel_mul u ω
  have h₅ := oddKernel_mul (u-s) ω
  rw [mul_sub ω u s,sin_sub] at h₅
  have h₆ := sin_sq_add_cos_sq (ω*s)
  have h₇ := sin_sq_add_cos_sq (ω*u)
  unfold pairKernel
  calc _ = ω^2*fejer s ω + ω^2*fejer u ω + ω^2*oddKernel s ω - ω^2*oddKernel u ω +
        ω^2*oddKernel (u-s) ω := by ring
    _ = _ := by
      rw [h₁,h₂,h₃,h₄,h₅]
      linear_combination -h₆ - h₇

lemma pairKernel_bounds (s u ω : ℝ) :
    0 ≤ pairKernel s u ω ∧ pairKernel s u ω ≤ 2*fejer s ω + 2*fejer u ω := by
  rcases eq_or_ne ω 0 with rfl | hω
  · simp only [pairKernel,fejer_zero,oddKernel_zero]
    constructor <;> nlinarith [sq_nonneg s,sq_nonneg u]
  · have hω₂ : 0 < ω^2 := by positivity
    constructor
    · refine le_of_mul_le_mul_left ?_ hω₂
      rw [pairKernel_mul,mul_zero]
      positivity
    · refine le_of_mul_le_mul_left ?_ hω₂
      have h₁ := fejer_mul s ω
      have h₂ := fejer_mul u ω
      have h₆ := sin_sq_add_cos_sq (ω*s)
      have h₇ := sin_sq_add_cos_sq (ω*u)
      rw [pairKernel_mul,show ω^2*(2*fejer s ω + 2*fejer u ω) =
        2*(ω^2*fejer s ω) + 2*(ω^2*fejer u ω) by ring,h₁,h₂]
      linarith [sq_nonneg (1 - cos (ω*s) - sin (ω*u)),sq_nonneg (1 - cos (ω*u) + sin (ω*s)),
        show (1 - cos (ω*s) + sin (ω*u))^2 + (1 - cos (ω*u) - sin (ω*s))^2 +
          ((1 - cos (ω*s) - sin (ω*u))^2 + (1 - cos (ω*u) + sin (ω*s))^2) =
          2*(2*(1 - cos (ω*s))) + 2*(2*(1 - cos (ω*u))) + 2*(sin (ω*s)^2 + cos (ω*s)^2 - 1) +
            2*(sin (ω*u)^2 + cos (ω*u)^2 - 1) by ring]

/-- The momentum factor vanishes only on a countable set, so its zeros can be ignored in identities
and inequalities between continuous functions of the momentum. -/
lemma Dk_dense : Dense {k : ℝ | Dk k ≠ 0} := by
  refine Measure.dense_of_ae (μ := volume) ?_
  filter_upwards [(Set.countable_range fun n : ℤ => (n:ℝ)*(2*π)).ae_notMem volume] with k hk
  refine fun hD => hk ?_
  have h₂ := Fibre.Dk_sq k
  rw [hD] at h₂
  exact (Real.cos_eq_one_iff k).mp (by linarith)

/-- A closed set of momenta that contains every momentum with a nonzero factor is everything. -/
lemma momentum_closed {s : Set ℝ} (hs : IsClosed s) (h : ∀ k, Dk k ≠ 0 → k ∈ s) (k : ℝ) : k ∈ s :=
  closure_minimal (s := {k | Dk k ≠ 0}) h hs (Dk_dense k)

/-- The sine transform of a finite measure is the imaginary part of its characteristic function. -/
lemma integral_sin_eq_im_charFun (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    ∫ ω, sin (ω*t) ∂μ = (charFun μ t).im := by
  rw [charFun_apply_real]
  have h : Integrable (fun ω : ℝ => Complex.exp (t*ω*Complex.I)) μ :=
    (integrable_const (1:ℝ)).mono' (by fun_prop) (ae_of_all _ fun ω => by
      rw [show (t:ℂ)*ω*Complex.I = ((t*ω:ℝ):ℂ)*Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I])
  refine Eq.trans ?_ (integral_im h)
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  change _ = (Complex.exp (t*ω*Complex.I)).im
  rw [show (t:ℂ)*ω*Complex.I = ((ω*t:ℝ):ℂ)*Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_im]

namespace Spectrum

variable (X : Spectrum)

/-- The odd part of the current spectrum at the momentum `k` on the time scale `t`. -/
def asymmetry (k t : ℝ) : ℝ := ∫ ω, oddKernel t ω ∂X.I k

lemma odd_integrable (k t : ℝ) : Integrable (oddKernel t) (X.I k) :=
  (integrable_const (t^2)).mono' (oddKernel_continuous t).aestronglyMeasurable
    (ae_of_all _ fun ω => oddKernel_norm t ω)

@[simp] lemma asymmetry_start (k : ℝ) : X.asymmetry k 0 = 0 := by simp [asymmetry]

lemma asymmetry_bounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ k t, |X.asymmetry k t| ≤ t^2*M := by
  obtain ⟨M,hM₀,hM⟩ := X.currentBound
  refine ⟨M,hM₀.le,fun k t => ?_⟩
  have h₁ := norm_integral_le_of_norm_le (integrable_const (t^2)) (μ := X.I k)
    (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (oddKernel_norm t ω))
  rw [integral_const,smul_eq_mul,mul_comm] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_left (hM k) (sq_nonneg t))

/-- The odd part of the change of the charge spectrum. -/
theorem asymmetry_sine (k t : ℝ) : Dk k^2/2*X.asymmetry k t =
    ∫ ω, (ω*t - sin (ω*t)) ∂X.S k := by
  have hf : Measurable fun ω : ℝ => ENNReal.ofReal (ω^2) := by fun_prop
  have h := integral_withDensity_eq_integral_toReal_smul (μ := X.S k) hf
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (oddKernel t)
  rw [X.ward,integral_smul_measure,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul] at h
  have h₁ : ∀ ω : ℝ, (ENNReal.ofReal (ω^2)).toReal • oddKernel t ω = 2*(ω*t - sin (ω*t)) :=
    fun ω => by rw [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,oddKernel_mul]
  simp only [h₁] at h
  rw [integral_const_mul] at h
  unfold asymmetry
  linarith

/-- The pair form of two times. -/
def pair (k s u : ℝ) : ℝ := X.variance k s + X.variance k u + X.asymmetry k s -
  X.asymmetry k u + X.asymmetry k (u-s)

lemma pair_integral (k s u : ℝ) : Integrable (pairKernel s u) (X.I k) ∧
    X.pair k s u = ∫ ω, pairKernel s u ω ∂X.I k := by
  have h₁ := X.fejer_integrable k s
  have h₂ := X.fejer_integrable k u
  have h₃ := X.odd_integrable k s
  have h₄ := X.odd_integrable k u
  have h₅ := X.odd_integrable k (u-s)
  refine ⟨(((h₁.add h₂).add h₃).sub h₄).add h₅,?_⟩
  change _ = ∫ ω, (((fejer s + fejer u) + oddKernel s) - oddKernel u + oddKernel (u-s)) ω ∂X.I k
  rw [integral_add' (((h₁.add h₂).add h₃).sub h₄) h₅,integral_sub' ((h₁.add h₂).add h₃) h₄,
    integral_add' (h₁.add h₂) h₃,integral_add' h₁ h₂]
  rfl

lemma pair_bounds (k s u : ℝ) :
    0 ≤ X.pair k s u ∧ X.pair k s u ≤ 2*X.variance k s + 2*X.variance k u := by
  obtain ⟨h₁,h₂⟩ := X.pair_integral k s u
  rw [h₂]
  refine ⟨integral_nonneg fun ω => (pairKernel_bounds s u ω).1,?_⟩
  have h₃ := (X.fejer_integrable k s).const_mul 2
  have h₄ := (X.fejer_integrable k u).const_mul 2
  refine (integral_mono h₁ (h₃.add h₄) fun ω => (pairKernel_bounds s u ω).2).trans (le_of_eq ?_)
  rw [integral_add' h₃ h₄,integral_const_mul,integral_const_mul]
  rfl

/-- The pair form for the charge spectrum. -/
theorem pair_square (k s u : ℝ) : Dk k^2*X.pair k s u =
    ∫ ω, ((1 - cos (ω*s) + sin (ω*u))^2 + (1 - cos (ω*u) - sin (ω*s))^2) ∂X.S k := by
  have hf : Measurable fun ω : ℝ => ENNReal.ofReal (ω^2) := by fun_prop
  have h := integral_withDensity_eq_integral_toReal_smul (μ := X.S k) hf
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (pairKernel s u)
  rw [X.ward,integral_smul_measure,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,
    ← (X.pair_integral k s u).2] at h
  rw [h]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,pairKernel_mul]

lemma pair_same (k s : ℝ) : X.pair k s s = 2*X.variance k s := by
  unfold pair; rw [sub_self,asymmetry_start]; ring

/-- The doubling defect of the asymmetry. -/
def doubling (k t : ℝ) : ℝ := 2*X.asymmetry k (t/2) - X.asymmetry k t

lemma doubling_pair (k t : ℝ) : X.doubling k t =
    X.pair k (t/2) t - X.variance k (t/2) - X.variance k t := by
  unfold doubling pair
  rw [show t-t/2 = t/2 by ring]; ring

lemma frequency_integrable (k : ℝ) : Integrable (fun ω : ℝ => ω) (X.S k) := by
  refine ((integrable_const (1:ℝ)).add (X.spin_sq_integrable k)).mono' (by fun_prop)
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs,Pi.add_apply]
  nlinarith [sq_abs ω,sq_nonneg (|ω|-1),abs_nonneg ω]

lemma sine_integrable (k t : ℝ) : Integrable (fun ω : ℝ => sin (ω*t)) (X.S k) :=
  (integrable_const (1:ℝ)).mono' (by fun_prop) (ae_of_all _ fun ω => abs_sin_le_one _)

/-- The asymmetry in terms of the mean frequency and of the sine transform. -/
theorem asymmetry_drift (k t : ℝ) : Dk k^2/2*X.asymmetry k t =
    t*(∫ ω, ω ∂X.S k) - ∫ ω, sin (ω*t) ∂X.S k := by
  rw [X.asymmetry_sine]
  refine (integral_sub ((X.frequency_integrable k).mul_const t) (X.sine_integrable k t)).trans ?_
  rw [integral_mul_const,mul_comm]

/-- The mean frequency does not contribute to the doubling defect. -/
theorem doubling_sine (k t : ℝ) : Dk k^2/2*X.doubling k t =
    (∫ ω, sin (ω*t) ∂X.S k) - 2*∫ ω, sin (ω*(t/2)) ∂X.S k := by
  unfold doubling
  linear_combination 2*X.asymmetry_drift k (t/2) - X.asymmetry_drift k t

lemma doubling_factor : ∃ A : ℝ, 0 ≤ A ∧ ∀ k t, Dk k^2*|X.doubling k t| ≤ A := by
  obtain ⟨B,hB⟩ := X.spinBound
  have hB₀ : 0 ≤ B := measureReal_nonneg.trans (hB 0)
  refine ⟨6*B,by positivity,fun k t => ?_⟩
  have h (t : ℝ) : |∫ ω, sin (ω*t) ∂X.S k| ≤ B := by
    have h₁ := norm_integral_le_of_norm_le (integrable_const (1:ℝ)) (μ := X.S k)
      (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (abs_sin_le_one (ω*t)))
    rw [integral_const,smul_eq_mul,mul_one] at h₁
    exact h₁.trans (hB k)
  have h₁ : Dk k^2*|X.doubling k t| = 2*|(∫ ω, sin (ω*t) ∂X.S k) - 2*∫ ω, sin (ω*(t/2)) ∂X.S k| := by
    rw [← X.doubling_sine,abs_mul,abs_of_nonneg (by positivity : 0 ≤ Dk k^2/2)]; ring
  have h₂ := abs_sub (∫ ω, sin (ω*t) ∂X.S k) (2*∫ ω, sin (ω*(t/2)) ∂X.S k)
  rw [abs_mul,abs_two] at h₂
  rw [h₁]
  linarith [h t,h (t/2)]

/-- **Growth from the doubling defect.** -/
theorem growth_of_doubling {a : ℝ → ℝ} {M C ν t₀ : ℝ} (hν : 1 < ν) (ht₀ : 1 ≤ t₀) (hM : 0 ≤ M)
    (hC : 0 ≤ C) (h₁ : ∀ t, |a t| ≤ t^2*M)
    (h₂ : ∀ t, t₀ ≤ t → |2*a (t/2) - a t| ≤ C*t^ν) {t : ℝ} (ht : 1 ≤ t) :
    |a t| ≤ (4*t₀^2*M + C/(1-2^(1-ν)))*t^ν := by
  have hq : (2:ℝ)^(1-ν) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hq₀ : 0 < 1-(2:ℝ)^(1-ν) := by linarith
  obtain ⟨B,hB⟩ : ∃ B, B = 4*t₀^2*M + C/(1-2^(1-ν)) := ⟨_,rfl⟩
  have hB₀ : 0 ≤ B := by rw [hB]; positivity
  have hBC : 2^(1-ν)*B + C ≤ B := by
    have h₃ : C ≤ B*(1-2^(1-ν)) := by
      rw [← div_le_iff₀ hq₀,hB]
      exact le_add_of_nonneg_left (by positivity)
    linarith
  rw [← hB]
  have hstep (n : ℕ) : ∀ t : ℝ, 1 ≤ t → t ≤ 2^(n+1)*t₀ → |a t| ≤ B*t^ν := by
    induction n with
    | zero =>
      intro t ht ht'
      rw [zero_add,pow_one] at ht'
      have h₃ : 1 ≤ t^ν := Real.one_le_rpow ht (by linarith)
      calc _ ≤ t^2*M := h₁ t
        _ ≤ (2*t₀)^2*M := by gcongr
        _ ≤ B*1 := by
          rw [hB,mul_one,mul_pow]
          have : 0 ≤ C/(1-2^(1-ν)) := by positivity
          linarith
        _ ≤ _ := by gcongr
    | succ n ih =>
      intro t ht ht'
      rcases le_total t (2^(n+1)*t₀) with h | h
      · exact ih t ht h
      have ht₂ : 2*t₀ ≤ t := le_trans (mul_le_mul_of_nonneg_right
        (le_self_pow₀ one_le_two (Nat.succ_ne_zero n)) (by linarith)) h
      have h₃ := ih (t/2) (by linarith) (by rw [pow_succ] at ht'; linarith)
      have h₄ := h₂ t (by linarith)
      have h₅ : 2*(t/2)^ν = 2^(1-ν)*t^ν := by
        rw [Real.div_rpow (by linarith) zero_le_two,Real.rpow_sub two_pos,Real.rpow_one]; ring
      have h₆ : |a t| ≤ 2*|a (t/2)| + |2*a (t/2) - a t| := by
        have := abs_sub_abs_le_abs_sub (a t) (2*a (t/2))
        rw [abs_sub_comm (a t),abs_mul,abs_two] at this
        linarith
      calc _ ≤ 2*(B*(t/2)^ν) + C*t^ν := by linarith
        _ = (2^(1-ν)*B + C)*t^ν := by linear_combination B*h₅
        _ ≤ _ := by gcongr
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt t (one_lt_two : (1:ℝ) < 2)
  refine hstep n t ht (hn.le.trans ?_)
  calc (2:ℝ)^n ≤ 2^(n+1)*1 := by rw [mul_one]; exact pow_le_pow_right₀ one_le_two (Nat.le_succ n)
    _ ≤ _ := by gcongr

/-- The asymmetry of the symmetrized spectrum is the odd part in the momentum. -/
lemma symm_asymmetry (k t : ℝ) :
    X.symm.asymmetry k t = (X.asymmetry k t - X.asymmetry (-k) t)/2 := by
  have hi (l : ℝ) : Integrable (oddKernel t) ((X.I l).map Neg.neg) := by
    rw [integrable_map_measure (oddKernel_continuous t).aestronglyMeasurable
      measurable_neg.aemeasurable]
    exact (X.odd_integrable l t).neg.congr (ae_of_all _ fun ω => (oddKernel_neg t ω).symm)
  change ∫ ω, oddKernel t ω ∂symmetrize X.I k = _
  rw [symmetrize,integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (by norm_num),
    integral_add_measure (X.odd_integrable k t) (hi _),integral_map measurable_neg.aemeasurable
      (oddKernel_continuous t).aestronglyMeasurable]
  simp only [oddKernel_neg]
  rw [integral_neg]
  unfold asymmetry
  ring

lemma symm_doubling (k t : ℝ) :
    X.symm.doubling k t = (X.doubling k t - X.doubling (-k) t)/2 := by
  unfold doubling
  rw [symm_asymmetry,symm_asymmetry]
  ring

lemma symm_doubling_odd (t : ℝ) : Function.Odd fun k => X.symm.doubling k t := by
  intro k
  simp only [symm_doubling,neg_neg]
  ring

end Spectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {E : Equilibrium H}

namespace Charge
variable (A : Charge E)

lemma phi_im_continuous (k : ℝ) : Continuous fun s => (E.phi A.j A.j k s).im := by
  have h : (fun s => (E.phi A.j A.j k s).im) = fun s => (charFun (E.μ A.j k) s).im := by
    funext s; rw [E.transform A.current]
  rw [h]
  exact Complex.continuous_im.comp continuous_charFun

/-- The asymmetry as a double time integral of the imaginary part of the current correlation. -/
theorem asymmetry_phi (k t : ℝ) : A.spectrum.asymmetry k t =
    (∫ s in (0:ℝ)..t, 2*(t-s)*(E.phi A.j A.j k s).im)/A.correlation.χ := by
  have hf : IsFiniteMeasure (volume.restrict (uIoc 0 t)) := by rw [uIoc]; infer_instance
  have hc : Continuous (Function.uncurry fun (s ω : ℝ) => 2*(t-s)*sin (ω*s)) := by fun_prop
  have hi : Integrable (Function.uncurry fun (s ω : ℝ) => 2*(t-s)*sin (ω*s))
      ((volume.restrict (uIoc 0 t)).prod (A.spectrum.I k)) := by
    refine Integrable.mono' (g := fun _ => 2*|t|) (integrable_const _) hc.aestronglyMeasurable ?_
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_le hc.norm.measurable measurable_const)]
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    refine ae_of_all _ fun ω => ?_
    change ‖2*(t-s)*sin (ω*s)‖ ≤ 2*|t|
    rw [norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_two]
    have h₁ : |t-s| ≤ |t| := by
      rcases le_total 0 t with h | h
      · rw [uIoc_of_le h] at hs
        rw [abs_of_nonneg h,abs_of_nonneg (by linarith [hs.2])]; linarith [hs.1]
      · rw [uIoc_of_ge h] at hs
        rw [abs_of_nonpos h,abs_of_nonpos (by linarith [hs.1])]; linarith [hs.2]
    calc _ ≤ 2*|t| *1 := by gcongr; exact abs_sin_le_one _
      _ = _ := mul_one _
  have h := intervalIntegral_integral_swap hi
  change (∫ ω, (∫ s in (0:ℝ)..t, 2*(t-s)*sin (ω*s)) ∂A.spectrum.I k) = _
  rw [← h,← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [integral_const_mul,integral_sin_eq_im_charFun,A.spectral_current,Complex.div_ofReal_im]
  ring

/-- The spectral function of two core vectors is periodic in the momentum. -/
lemma _root_.Kpz.ThermalTransport.Equilibrium.phi_periodic (E : Equilibrium H) (a b : H) (k s : ℝ)
    (j : ℤ) : E.phi a b (k + j*(2*π)) s = E.phi a b k s := by
  unfold Equilibrium.phi
  refine tsum_congr fun x => ?_
  congr 1
  unfold ph
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-(j*x),by push_cast; ring⟩

lemma asymmetry_periodic (k t : ℝ) (j : ℤ) :
    A.spectrum.asymmetry (k + j*(2*π)) t = A.spectrum.asymmetry k t := by
  simp only [A.asymmetry_phi,E.phi_periodic]

/-- The asymmetry is a continuous function of the momentum. -/
lemma asymmetry_continuous (t : ℝ) : Continuous fun k => A.spectrum.asymmetry k t :=
  A.weak (BoundedContinuousFunction.ofNormedAddCommGroup (oddKernel t) (oddKernel_continuous t) (t^2)
    (oddKernel_norm t))

lemma doubling_continuous (t : ℝ) : Continuous fun k => A.spectrum.symm.doubling k t := by
  have h : Continuous fun k => A.spectrum.doubling k t :=
    ((A.asymmetry_continuous (t/2)).const_mul 2).sub (A.asymmetry_continuous t)
  simp only [Spectrum.symm_doubling]
  exact (h.sub (h.comp continuous_neg)).div_const 2

lemma doubling_periodic (t : ℝ) : Function.Periodic (fun k => A.spectrum.symm.doubling k t) (2*π) := by
  have h (k : ℝ) (j : ℤ) : A.spectrum.doubling (k + j*(2*π)) t = A.spectrum.doubling k t := by
    unfold Spectrum.doubling
    rw [A.asymmetry_periodic,A.asymmetry_periodic]
  intro k
  have h₁ := h k 1
  have h₂ := h (-k) (-1)
  push_cast at h₁ h₂
  simp only [Spectrum.symm_doubling]
  rw [show k+2*π = k+1*(2*π) by ring,h₁,show -(k+1*(2*π)) = -k + -1*(2*π) by ring,h₂]

/-- The asymmetry depends on the momentum in a Lipschitz way. -/
theorem asymmetry_lipschitz {C : ℝ} {p : ℕ} (hC : 0 ≤ C) (h : E.Tempered A.j C p) (k l : ℝ) {t : ℝ}
    (ht : 0 ≤ t) : |A.spectrum.asymmetry k t - A.spectrum.asymmetry l t| ≤
      |k-l| *(2*C/A.correlation.χ*(1+t)^(p+2)) := by
  have hχ := A.correlation.χ_pos
  have hc (k : ℝ) : IntervalIntegrable (fun s => 2*(t-s)*(E.phi A.j A.j k s).im) volume 0 t :=
    ((by fun_prop : Continuous fun s => 2*(t-s)).mul (A.phi_im_continuous k)).intervalIntegrable _ _
  rw [A.asymmetry_phi,A.asymmetry_phi,← sub_div,← intervalIntegral.integral_sub (hc k) (hc l),
    abs_div,abs_of_pos hχ,div_le_iff₀ hχ,← Real.norm_eq_abs]
  have hb : ∀ s ∈ uIoc 0 t, ‖2*(t-s)*(E.phi A.j A.j k s).im - 2*(t-s)*(E.phi A.j A.j l s).im‖ ≤
      2*t*(|k-l| *(C*(1+t)^p)) := by
    intro s hs
    rw [uIoc_of_le ht] at hs
    rw [← mul_sub,← Complex.sub_im,norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_two,abs_of_nonneg (by linarith [hs.2] : 0 ≤ t-s)]
    have h₁ := (Complex.abs_im_le_norm _).trans (E.phi_sub_le A.current h k l hs.1.le)
    have h₂ : (1+s)^p ≤ (1+t)^p := pow_le_pow_left₀ (by linarith [hs.1]) (by linarith [hs.2]) p
    have h₃ : |k-l| *(C*(1+s)^p) ≤ |k-l| *(C*(1+t)^p) := by gcongr
    exact mul_le_mul (by linarith [hs.1]) (h₁.trans h₃) (abs_nonneg _) (by positivity)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
  rw [sub_zero,abs_of_nonneg ht]
  have h₄ : t*t ≤ (1+t)^2 := by nlinarith
  have h₅ : 0 ≤ |k-l| *(2*C*(1+t)^p) := by positivity
  calc _ = |k-l| *(2*C*(1+t)^p)*(t*t) := by ring
    _ ≤ |k-l| *(2*C*(1+t)^p)*(1+t)^2 := mul_le_mul_of_nonneg_left h₄ h₅
    _ = _ := by rw [pow_add]; field_simp

end Charge

end Kpz.ThermalTransport
