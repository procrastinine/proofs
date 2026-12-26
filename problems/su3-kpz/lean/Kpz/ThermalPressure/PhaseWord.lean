import Kpz.ThermalPressure.PhaseDifference
import Kpz.ThermalPressure.PhaseCharge

/-!
# The frequency as a word in one row

The frequency of a row is a combination of derivatives of its real phase
at the origin. Replacing each derivative by a forward difference quotient
and rounding the coefficients of the phase increments down to integers
turns the exponential of `i t` times the frequency into a product of
integer powers of the row at finitely many real rapidities, with an
explicit error in mean.
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut fwdDiff
open scoped Topology BigOperators ContDiff ENNReal

open Metric Set
open scoped ComplexConjugate

namespace Kpz.ThermalPressure

lemma norm_prod_sub_prod {ι : Type*} (s : Finset ι) (a b : ι → ℂ) (ha : ∀ i ∈ s, ‖a i‖ ≤ 1)
    (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) : ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj,Finset.prod_insert hj,Finset.sum_insert hj]
    have h₁ : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i := by ring
    have hpb : ‖∏ i ∈ s, b i‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        (fun i hi => hb i (Finset.mem_insert_of_mem hi))
    have hih := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
      (fun i hi => hb i (Finset.mem_insert_of_mem hi))
    have haj := ha j (Finset.mem_insert_self j s)
    rw [h₁]
    calc ‖a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i‖
        ≤ ‖a j‖ * ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ + ‖a j - b j‖ * ‖∏ i ∈ s, b i‖ := by
          rw [← norm_mul,← norm_mul]; exact norm_add_le _ _
      _ ≤ 1 * ∑ i ∈ s, ‖a i - b i‖ + ‖a j - b j‖ * 1 := by
          gcongr
      _ = ‖a j - b j‖ + ∑ i ∈ s, ‖a i - b i‖ := by ring

lemma norm_exp_sub_exp (x y : ℝ) :
    ‖Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y)‖ ≤ |x - y| := by
  have h₁ : Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y) =
      Complex.exp (Complex.I * y) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub,mul_one,← Complex.exp_add]
    push_cast
    ring_nf
  rw [h₁,norm_mul,Complex.norm_exp_I_mul_ofReal,one_mul]
  simpa using Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y)

namespace Frequency

/-- The coefficients of the `n`-th forward difference. -/
def coeff (n k : ℕ) : ℝ := (-1)^(n-k) * n.choose k

lemma iter_eq (h : ℝ) (g : ℝ → ℝ) (n : ℕ) (x : ℝ) {K : ℕ} (hK : n ≤ K) :
    (fwdDiff h)^[n] g x = ∑ k ∈ Finset.range (K+1), coeff n k * g (x + k * h) := by
  rw [fwdDiff_iter_eq_sum_shift]
  have hs : Finset.range (n+1) ⊆ Finset.range (K+1) := Finset.range_subset_range.mpr (by omega)
  rw [← Finset.sum_subset hs]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [zsmul_eq_mul,nsmul_eq_mul,coeff]
    push_cast
    ring
  · intro k _ hk
    simp only [Finset.mem_range,not_lt] at hk
    rw [coeff,Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma coeff_sum {n : ℕ} (hn : 1 ≤ n) {K : ℕ} (hK : n ≤ K) :
    ∑ k ∈ Finset.range (K+1), coeff n k = 0 := by
  have h₁ := iter_eq 1 (fun _ => (1:ℝ)) n 0 hK
  have h₂ : (fwdDiff (1:ℝ))^[n] (fun _ => (1:ℝ)) = fun _ => 0 := by
    obtain ⟨m,rfl⟩ : ∃ m, n = m + 1 := ⟨n-1,by omega⟩
    rw [Function.iterate_succ_apply,fwdDiff_const]
    clear h₁ hK hn
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply',ih,fwdDiff_const]
  rw [h₂] at h₁
  simpa using h₁.symm

variable (c : ThermalHierarchy.Flows) (r : ℕ)

/-- The largest order of a derivative in the frequency. -/
def order : ℕ := c.support.sup (· + r)

lemma le_order {j : ℕ} (hj : j ∈ c.support) : j + r ≤ order c r :=
  Finset.le_sup (f := (· + r)) hj

/-- The coefficient of the increment of the phase at `k h` in the difference frequency. -/
def weight (h t : ℝ) (k : ℕ) : ℝ := t * ∑ j ∈ c.support, c j * ((h^(j+r))⁻¹ * coeff (j+r) k)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {F : Ω → ℂ → ℂ} {T B : ℝ}

/-- Integer powers of quotients of the row at real rapidities. -/
def word (F : Ω → ℂ → ℂ) (h t : ℝ) (w : Ω) : ℂ :=
  ∏ k ∈ Finset.range (order c r + 1), (F w ((k*h : ℝ) : ℂ) * conj (F w 0)) ^ ⌊weight c r h t k⌋

variable {c r}

omit [MeasurableSpace Ω] in
lemma frequency_eq (w : Ω) :
    frequency F c r w = ∑ j ∈ c.support, c j * iteratedDeriv (j+r) (realPhase F w) 0 := rfl

omit [MeasurableSpace Ω] in
/-- Pointwise error of the word. -/
lemma word_error (hp : ∀ w, PhasePath (F w)) (hr : 1 ≤ r) (h t : ℝ) (w : Ω) :
    ‖Complex.exp (Complex.I * ((t * frequency F c r w : ℝ) : ℂ)) - word c r F h t w‖ ≤
      |t| * ∑ j ∈ c.support, |c j| * |Difference.err h (j+r) (realPhase F w) 0| +
        ∑ k ∈ Finset.range (order c r + 1), |realPhase F w (k*h) - realPhase F w 0| := by
  set φ := realPhase F w
  have hφ (y : ℝ) : F w y = Complex.exp (Complex.I * (φ y : ℂ)) := realPhase_exp (hp w) y
  -- the difference frequency
  have hd : t * ∑ j ∈ c.support, c j * ((h^(j+r))⁻¹ * (fwdDiff h)^[j+r] φ 0) =
      ∑ k ∈ Finset.range (order c r + 1), weight c r h t k * (φ (k*h) - φ 0) := by
    have h₁ (j : ℕ) (hj : j ∈ c.support) : (fwdDiff h)^[j+r] φ 0 =
        ∑ k ∈ Finset.range (order c r + 1), coeff (j+r) k * (φ (k*h) - φ 0) := by
      rw [iter_eq h φ (j+r) 0 (le_order c r hj)]
      simp only [zero_add,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
        coeff_sum (by omega) (le_order c r hj),zero_mul,sub_zero]
    rw [Finset.sum_congr rfl fun j hj => by rw [h₁ j hj]]
    simp only [weight,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have he : t * frequency F c r w = t * ∑ j ∈ c.support, c j * ((h^(j+r))⁻¹ *
      (fwdDiff h)^[j+r] φ 0) - t * ∑ j ∈ c.support, c j * Difference.err h (j+r) φ 0 := by
    rw [frequency_eq,← mul_sub,← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Difference.err]
    ring
  -- the word
  have hw : word c r F h t w = ∏ k ∈ Finset.range (order c r + 1),
      Complex.exp (Complex.I * ((⌊weight c r h t k⌋ * (φ (k*h) - φ 0) : ℝ) : ℂ)) := by
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [hφ,show (0:ℂ) = ((0:ℝ):ℂ) by simp,hφ,← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,← Complex.exp_add,
      ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  have hx : Complex.exp (Complex.I * ((t * ∑ j ∈ c.support, c j * ((h^(j+r))⁻¹ *
      (fwdDiff h)^[j+r] φ 0) : ℝ) : ℂ)) = ∏ k ∈ Finset.range (order c r + 1),
      Complex.exp (Complex.I * ((weight c r h t k * (φ (k*h) - φ 0) : ℝ) : ℂ)) := by
    rw [hd,← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum]
  calc ‖Complex.exp (Complex.I * ((t * frequency F c r w : ℝ) : ℂ)) - word c r F h t w‖
      ≤ ‖Complex.exp (Complex.I * ((t * frequency F c r w : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((t * ∑ j ∈ c.support, c j * ((h^(j+r))⁻¹ *
            (fwdDiff h)^[j+r] φ 0) : ℝ) : ℂ))‖ +
        ‖Complex.exp (Complex.I * ((t * ∑ j ∈ c.support, c j * ((h^(j+r))⁻¹ *
            (fwdDiff h)^[j+r] φ 0) : ℝ) : ℂ)) - word c r F h t w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ |t| * ∑ j ∈ c.support, |c j| * |Difference.err h (j+r) φ 0| +
        ∑ k ∈ Finset.range (order c r + 1), |φ (k*h) - φ 0| := by
      refine add_le_add ?_ ?_
      · refine (norm_exp_sub_exp _ _).trans ?_
        rw [he,sub_sub_cancel_left,abs_neg,abs_mul]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_)
          (abs_nonneg _)
        simp only [abs_mul]
      · rw [hx,hw]
        refine (norm_prod_sub_prod _ _ _ (fun k _ => by rw [Complex.norm_exp_I_mul_ofReal])
          (fun k _ => by rw [Complex.norm_exp_I_mul_ofReal])).trans
          (Finset.sum_le_sum fun k _ => (norm_exp_sub_exp _ _).trans ?_)
        rw [← sub_mul,abs_mul]
        refine mul_le_of_le_one_left (abs_nonneg _) ?_
        rw [abs_le]
        constructor <;> linarith [Int.floor_le (weight c r h t k),Int.lt_floor_add_one (weight c r h t k)]

omit [MeasurableSpace Ω] in
lemma realPhase_contDiff (hp : PhasePath (F w)) : ContDiff ℝ ∞ (realPhase F w) :=
  realPhase_smooth hp

omit [MeasurableSpace Ω] in
lemma realPhase_one (hp : PhasePath (F w)) : ContDiff ℝ 1 (realPhase F w) :=
  (realPhase_smooth hp).of_le (by exact_mod_cast le_top (a := (1:ℕ∞)))

lemma radius_anti {i j : ℕ} (hij : i ≤ j) : PhaseEnergy.jetRadius j ≤ PhaseEnergy.jetRadius i := by
  unfold PhaseEnergy.jetRadius
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) hij)

attribute [local irreducible] realPhase stripPhase in
/-- The mean error of the word. -/
theorem word_moment (hE : PhaseEnergy μ F T B) (hT : 1/2 ≤ T)
    (ha : StripMean μ (fun w => stripPhase (F w))) (hr : 1 ≤ r) {h : ℝ} (hh : 0 < h)
    (hK : order c r * h ≤ PhaseEnergy.jetRadius (order c r + 1)) (t : ℝ) :
    ∫⁻ w, ‖Complex.exp (Complex.I * ((t * frequency F c r w : ℝ) : ℂ)) - word c r F h t w‖ₑ ∂μ ≤
      ENNReal.ofReal (|t| * ∑ j ∈ c.support, |c j| * ((j+r:ℕ) * h *
        ((μ.real univ + PhaseEnergy.jetCost (j+r+1) * B)/2)) +
        ∑ k ∈ Finset.range (order c r + 1), (k:ℝ) * h * PhaseEnergy.slope μ B) := by
  have hm₀ := realPhase_measurable (F := F) ha 0
  simp only [iteratedDeriv_zero] at hm₀
  have hm₁ := realPhase_measurable (F := F) ha 1
  simp only [iteratedDeriv_one] at hm₁
  have he (j : ℕ) : Measurable fun w => Difference.err h (j+r) (realPhase F w) 0 :=
    (Difference.err_measurable (realPhase F) (realPhase_measurable ha) (j+r)).comp
      (f := fun w => (w,(0:ℝ))) (measurable_id.prodMk measurable_const)
  have hd (k : ℕ) : Measurable fun w => realPhase F w (k*h) - realPhase F w 0 :=
    (hm₀.comp (f := fun w => (w,(k*h:ℝ))) (measurable_id.prodMk measurable_const)).sub
      (hm₀.comp (f := fun w => (w,(0:ℝ))) (measurable_id.prodMk measurable_const))
  have hs := hE.slope_nonneg
  have hpt (w : Ω) :
      ‖Complex.exp (Complex.I * ((t * frequency F c r w : ℝ) : ℂ)) - word c r F h t w‖ₑ ≤
        ENNReal.ofReal |t| * ∑ j ∈ c.support, ENNReal.ofReal |c j| *
          ‖Difference.err h (j+r) (realPhase F w) 0‖ₑ +
          ∑ k ∈ Finset.range (order c r + 1), ‖realPhase F w (k*h) - realPhase F w 0‖ₑ := by
    rw [← ofReal_norm_eq_enorm]
    refine (ENNReal.ofReal_le_ofReal (word_error hE.phase hr h t w)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (abs_nonneg _),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
    simp only [ENNReal.ofReal_mul (abs_nonneg _),Real.enorm_eq_ofReal_abs]
  have hS (j : ℕ) (hj : j ∈ c.support) : ∫⁻ w, ‖Difference.err h (j+r) (realPhase F w) 0‖ₑ ∂μ ≤
      ENNReal.ofReal ((j+r:ℕ) * h * ((μ.real univ + PhaseEnergy.jetCost (j+r+1) * B)/2)) := by
    refine Difference.err_moment (realPhase F) (fun w => realPhase_contDiff (hE.phase w))
      (realPhase_measurable ha) hh (j+r)
      (by have := PhaseEnergy.jetCost_nonneg (j+r+1); have := hE.large; positivity) ?_
    intro τ hτ
    refine realPhase_moment hE hT ha (j+r) ?_
    have hτ₀ : 0 ≤ τ := hτ.1
    rw [abs_of_nonneg hτ₀]
    have h₁ : ((j+r:ℕ):ℝ) * h ≤ order c r * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast le_order c r hj) hh.le
    have h₂ := radius_anti (Nat.succ_le_succ (le_order c r hj))
    linarith [hτ.2]
  have hD (k : ℕ) : ∫⁻ w, ‖realPhase F w (k*h) - realPhase F w 0‖ₑ ∂μ ≤
      ENNReal.ofReal (k * h * PhaseEnergy.slope μ B) := by
    have := Difference.shift_moment (μ := μ) (realPhase F)
      (fun w => realPhase_one (hE.phase w))
      hm₁ (x := 0) (a := k*h) (by positivity)
      (fun τ _ => realPhase_slope hE (by linarith) τ) (s := k*h) (by positivity) le_rfl
    simpa using this
  calc ∫⁻ w, ‖Complex.exp (Complex.I * ((t * frequency F c r w : ℝ) : ℂ)) - word c r F h t w‖ₑ ∂μ
      ≤ ∫⁻ w, (ENNReal.ofReal |t| * ∑ j ∈ c.support, ENNReal.ofReal |c j| *
          ‖Difference.err h (j+r) (realPhase F w) 0‖ₑ +
          ∑ k ∈ Finset.range (order c r + 1), ‖realPhase F w (k*h) - realPhase F w 0‖ₑ) ∂μ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal |t| * ∑ j ∈ c.support, ENNReal.ofReal |c j| *
          ∫⁻ w, ‖Difference.err h (j+r) (realPhase F w) 0‖ₑ ∂μ +
          ∑ k ∈ Finset.range (order c r + 1), ∫⁻ w, ‖realPhase F w (k*h) - realPhase F w 0‖ₑ ∂μ := by
        have hm₂ : Measurable fun w => ∑ j ∈ c.support, ENNReal.ofReal |c j| *
            ‖Difference.err h (j+r) (realPhase F w) 0‖ₑ :=
          Finset.measurable_sum _ fun j _ => (he j).enorm.const_mul _
        rw [lintegral_add_left (hm₂.const_mul _),lintegral_const_mul _ hm₂,
          lintegral_finsetSum _ fun j _ => (he j).enorm.const_mul _,
          lintegral_finsetSum _ fun k _ => (hd k).enorm]
        simp only [lintegral_const_mul _ (he _).enorm]
    _ ≤ ENNReal.ofReal |t| * ∑ j ∈ c.support, ENNReal.ofReal |c j| *
          ENNReal.ofReal ((j+r:ℕ) * h * ((μ.real univ + PhaseEnergy.jetCost (j+r+1) * B)/2)) +
          ∑ k ∈ Finset.range (order c r + 1), ENNReal.ofReal (k * h * PhaseEnergy.slope μ B) := by
        gcongr with j hj k
        · exact hS j hj
        · exact hD k
    _ = _ := by
        have hB := hE.large
        rw [ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun j _ => by
            have := PhaseEnergy.jetCost_nonneg (j+r+1); positivity)) (Finset.sum_nonneg
            fun k _ => by positivity),ENNReal.ofReal_mul (abs_nonneg _),
          ENNReal.ofReal_sum_of_nonneg (fun j _ => by
            have := PhaseEnergy.jetCost_nonneg (j+r+1); positivity),
          ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
        simp only [ENNReal.ofReal_mul (abs_nonneg _)]

end Frequency

end Kpz.ThermalPressure
