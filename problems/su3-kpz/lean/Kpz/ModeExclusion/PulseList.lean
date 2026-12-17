import Kpz.Profile.LimitPoisson

/-!
# Iterating a pulse estimate over a Poisson list of rows

The change of a scalar pulse differs from its leading spin term by a remainder.
On concatenating two lists there is an extra pairing of the spin cuts in the
two lists. We first estimate this pairing at fixed counts, then group the
lists into two independent Poisson halves. Only the second moments of spin
cuts are needed for the accumulated error.
-/
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal

namespace Kpz.ModeExclusion.Poisson

open Kpz.Profile

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
  {f b : List X → ℝ}

/-- Take a finite list of rows from the stationary sequence. -/
def rows (n : ℕ) (x : ℕ → X) := List.ofFn (fun i : Fin n => x i)

/-- Mean cost for a fixed number of rows. -/
def fixed (ν : Measure X) [IsProbabilityMeasure ν] (f : List X → ℝ) (n : ℕ) :=
  ∫ x, f (rows n x) ∂Measure.infinitePi (fun _ : ℕ => ν)

/-- The mean for a single row. -/
def single (ν : Measure X) (f : List X → ℝ) := ∫ x, f [x] ∂ν

/-- Mean cost at the given Poisson intensity. -/
def cost (ν : Measure X) [IsProbabilityMeasure ν] (f : List X → ℝ) (r : ℝ≥0) :=
  ∫ n, fixed ν f n ∂poissonMeasure r

/-- A nonnegative cost integrable at every fixed length. -/
structure Expense (ν : Measure X) [IsProbabilityMeasure ν] (f : List X → ℝ) : Prop where
  nonneg : ∀ l, 0 ≤ f l
  empty : f [] = 0
  measurable : ∀ n, Measurable (fun x => f (rows n x))
  integrable : ∀ n, Integrable (fun x => f (rows n x))
    (Measure.infinitePi fun _ : ℕ => ν)

lemma Expense.single_nonneg (hf : Expense ν f) : 0 ≤ single ν f :=
  integral_nonneg fun x => hf.nonneg [x]

lemma Expense.fixed_nonneg (hf : Expense ν f) (n : ℕ) : 0 ≤ fixed ν f n :=
  integral_nonneg fun _ => hf.nonneg _

lemma Expense.cost_nonneg (hf : Expense ν f) (r : ℝ≥0) : 0 ≤ cost ν f r :=
  integral_nonneg hf.fixed_nonneg

lemma Expense.fixed_zero (hf : Expense ν f) : fixed ν f 0 = 0 := by
  simp [fixed, rows, hf.empty]

lemma Expense.fixed_one (hf : Expense ν f) : fixed ν f 1 = single ν f := by
  have h : Measurable (fun x => f [x]) := by
    simpa [Function.comp_def, rows, List.ofFn_succ] using
      (hf.measurable 1).comp (show Measurable (fun x : X => fun _ : ℕ => x) by fun_prop)
  let P := measurePreserving_eval_infinitePi (fun _ : ℕ => ν) 0
  unfold fixed single
  conv_rhs => rw [← P.map_eq, integral_map P.measurable.aemeasurable h.aestronglyMeasurable]
  simp [rows, List.ofFn_succ, Function.eval]

private def shift (n : ℕ) (x : ℕ → X) := fun i => x (n+i)

private lemma shift_preserving (n : ℕ) :
    MeasurePreserving (shift n) (Measure.infinitePi fun _ : ℕ => ν)
      (Measure.infinitePi fun _ : ℕ => ν) := by
  refine ⟨by unfold shift; fun_prop, ?_⟩
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => ν)
    (f := fun i => n+i) (fun i j h => Nat.add_left_cancel h)

private lemma Expense.shift_add (hf : Expense ν f) (m n : ℕ) :
    Integrable (fun x => f (rows n (shift m x))) (Measure.infinitePi fun _ : ℕ => ν) ∧
    (∫ x, f (rows n (shift m x)) ∂Measure.infinitePi (fun _ : ℕ => ν)) = fixed ν f n := by
  have P := shift_preserving (ν := ν) m
  refine ⟨(P.integrable_comp (hf.measurable n).aestronglyMeasurable).mpr (hf.integrable n), ?_⟩
  unfold fixed
  conv_rhs => rw [← P.map_eq, integral_map P.measurable.aemeasurable
    (hf.measurable n).aestronglyMeasurable]

/-- The second moment bound uses the triangle inequality on spin cuts.
The extra pairing in the first inequality of the pulse estimate is
controlled by the same second moments. -/
structure Pulse (ν : Measure X) [IsProbabilityMeasure ν] (f b : List X → ℝ) : Prop where
  remainder : Expense ν f
  spin : Expense ν b
  add_spin : ∀ l k (w : ℝ), 0 < w →
    b (l ++ k) ≤ (1+w)*b l + (1+w⁻¹)*b k
  add_remainder : ∀ l k (w : ℝ), 0 < w →
    f (l ++ k) ≤ f l + f k + (w * b l + w⁻¹ * b k)/2

omit [MeasurableSpace X] in
private lemma rows_add (m n : ℕ) (x : ℕ → X) :
    rows (m+n) x = rows m x ++ rows n (shift m x) := by
  rw [rows, List.ofFn_add]
  rfl

lemma Pulse.fixed_spin (h : Pulse ν f b) (m n : ℕ) {w : ℝ} (hw : 0 < w) :
    fixed ν b (m+n) ≤ (1+w)*fixed ν b m + (1+w⁻¹)*fixed ν b n := by
  obtain ⟨hi,he⟩ := h.spin.shift_add m n
  have h1 := (h.spin.integrable m).const_mul (1+w)
  have h2 := hi.const_mul (1+w⁻¹)
  apply (integral_mono (h.spin.integrable (m+n)) (h1.add h2) (fun x => ?_)).trans_eq
  · simp only [Pi.add_apply]
    rw [integral_add h1 h2, integral_const_mul, integral_const_mul, he]
    rfl
  · simp only [rows_add]
    exact h.add_spin _ _ w hw

lemma Pulse.fixed_remainder (h : Pulse ν f b) (m n : ℕ) {w : ℝ} (hw : 0 < w) :
    fixed ν f (m+n) ≤ fixed ν f m + fixed ν f n +
        (w * fixed ν b m + w⁻¹ * fixed ν b n)/2 := by
  obtain ⟨hi,he⟩ := h.spin.shift_add m n
  obtain ⟨hj,hd⟩ := h.remainder.shift_add m n
  have h1 := (h.spin.integrable m).const_mul w
  have h2 := hi.const_mul (w⁻¹)
  have h3 : Integrable (fun x => f (rows m x) + f (rows n (shift m x)))
      (Measure.infinitePi fun _ : ℕ => ν) := (h.remainder.integrable m).add hj
  have h4 := (h1.add h2).div_const 2
  apply (integral_mono (h.remainder.integrable (m+n)) (h3.add h4) (fun x => ?_)).trans_eq
  · simp only [Pi.add_apply] at h3 h4 ⊢
    rw [integral_add h3 h4, integral_add (h.remainder.integrable m) hj, integral_div,
      integral_add h1 h2, integral_const_mul, integral_const_mul, hd, he]
    rfl
  · simp only [rows_add]
    exact h.add_remainder _ _ w hw

/-- A simple estimate obtained by adding one row at a time. The quadratic
factor in the second inequality counts pairs of distinct jumps. -/
lemma Pulse.elementary (h : Pulse ν f b) (n : ℕ) :
    fixed ν b n ≤ (n:ℝ)^2 * single ν b ∧
    fixed ν f n ≤ (n:ℝ) * single ν f + (n:ℝ)*(n-1)*(single ν b/2) := by
  induction n with
  | zero => simp [h.spin.fixed_zero, h.remainder.fixed_zero]
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      simp [h.spin.fixed_one, h.remainder.fixed_one]
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
    have hw := inv_pos.mpr hn'
    obtain ⟨hb,hf⟩ := ih
    constructor
    · apply (h.fixed_spin n 1 hw).trans
      rw [h.spin.fixed_one, inv_inv]
      apply (add_le_add_left (mul_le_mul_of_nonneg_left hb
        (show 0 ≤ 1 + (n:ℝ)⁻¹ by positivity)) _).trans_eq
      push_cast
      field_simp
      ring
    · apply (h.fixed_remainder n 1 hw).trans
      rw [h.spin.fixed_one, h.remainder.fixed_one, inv_inv]
      refine (add_le_add (add_le_add_left hf _) (div_le_div_of_nonneg_right
        (add_le_add_left (mul_le_mul_of_nonneg_left hb hw.le) _) (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
      push_cast
      field_simp
      ring

private lemma poisson_bias (r : ℝ≥0) {g : ℕ → ℝ}
    (hg : Integrable (fun n => g (n+1)) (poissonMeasure r)) :
    (∫ n : ℕ, (n:ℝ) * g n ∂poissonMeasure r) = (r:ℝ) * ∫ n, g (n+1) ∂poissonMeasure r := by
  rw [integral_poissonMeasure]
  let F : ℕ → ℝ := fun n =>
    (Real.exp (-(r:ℝ))*(r:ℝ)^n / (n.factorial:ℝ)) • ((n:ℝ) * g n)
  have h0 : (∑ i ∈ range 1, F i) = 0 := by simp [F]
  have he : HasSum (fun n => F (n+1))
      ((r:ℝ) * ∫ n, g (n+1) ∂poissonMeasure r) := by
    refine ((hasSum_integral_poissonMeasure hg).mul_left (r:ℝ)).congr_fun (fun n => ?_)
    simp only [F, smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, pow_succ, Nat.cast_add,
      Nat.cast_one]
    field_simp
  rw [hasSum_nat_add_iff, h0, add_zero] at he
  exact he.tsum_eq

private lemma count_integrable (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n:ℝ)) (poissonMeasure r) := by
  refine (poisson_moment r 1).1.mono' Measurable.of_discrete.aestronglyMeasurable
    (.of_forall fun n => ?_)
  simp

lemma mean_count (r : ℝ≥0) : (∫ n : ℕ, (n:ℝ) ∂poissonMeasure r) = r := by
  simpa using poisson_bias (g := fun _ => 1) r (integrable_const _)

private lemma pairs_integrable (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n:ℝ)*(n-1)) (poissonMeasure r) := by
  refine (poisson_moment r 2).1.mono' Measurable.of_discrete.aestronglyMeasurable
    (.of_forall fun n => ?_)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [(Nat.cast_nonneg (α := ℝ) n)]

lemma mean_pairs (r : ℝ≥0) :
    (∫ n : ℕ, (n:ℝ)*(n-1) ∂poissonMeasure r) = (r:ℝ)^2 := by
  rw [poisson_bias (g := fun n => (n:ℝ)-1)]
  · simp [mean_count, sq]
  · simpa using count_integrable r

lemma Expense.sample_cost (hf : Expense ν f) {r : ℝ≥0}
    (hi : Integrable (fixed ν f) (poissonMeasure r)) :
    Integrable (fun p => f (rows p.1 p.2)) (sampleLaw r ν) ∧
    (∫ p, f (rows p.1 p.2) ∂sampleLaw r ν) = cost ν f r := by
  have h : Integrable (fun p => f (rows p.1 p.2)) (sampleLaw r ν) := by
    have hm : Measurable (fun p : Sample X => f (rows p.1 p.2)) :=
      measurable_from_prod_countable_right hf.measurable
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨.of_forall hf.integrable, ?_⟩
    simp_rw [Real.norm_of_nonneg (hf.nonneg _)]
    exact hi
  exact ⟨h, integral_prod _ h⟩

lemma Pulse.spin_cost (h : Pulse ν f b) (r : ℝ≥0) :
    Integrable (fixed ν b) (poissonMeasure r) ∧
    cost ν b r ≤ (r:ℝ)*(1+r)*single ν b := by
  have hi : Integrable (fun n : ℕ => (n:ℝ)^2) (poissonMeasure r) := by
    convert (pairs_integrable r).add (count_integrable r) using 1
    ext1 n
    simp only [Pi.add_apply]
    ring
  have hu : Integrable (fixed ν b) (poissonMeasure r) :=
    (hi.mul_const (single ν b)).mono' Measurable.of_discrete.aestronglyMeasurable
      (.of_forall fun n => by rw [Real.norm_of_nonneg (h.spin.fixed_nonneg _)]
                              exact (h.elementary n).1)
  refine ⟨hu,(integral_mono hu (hi.mul_const (single ν b)) (fun n =>
    (h.elementary n).1)).trans_eq ?_⟩
  rw [integral_mul_const]
  simp_rw [show ∀ n : ℕ, (n:ℝ)^2 = (n:ℝ)*(n-1) + n by intro n; ring]
  rw [integral_add (pairs_integrable r) (count_integrable r), mean_pairs, mean_count]
  ring

lemma Pulse.remainder_cost (h : Pulse ν f b) (r : ℝ≥0) :
    Integrable (fixed ν f) (poissonMeasure r) ∧
    cost ν f r ≤ (r:ℝ)*single ν f + (r:ℝ)^2*(single ν b/2) := by
  have h1 := (count_integrable r).mul_const (single ν f)
  have h2 := (pairs_integrable r).mul_const (single ν b/2)
  have hu : Integrable (fixed ν f) (poissonMeasure r) :=
    (h1.add h2).mono' Measurable.of_discrete.aestronglyMeasurable
      (.of_forall fun n => by rw [Real.norm_of_nonneg (h.remainder.fixed_nonneg _)]
                              exact (h.elementary n).2)
  refine ⟨hu, (integral_mono hu (h1.add h2) (fun n => (h.elementary n).2)).trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add h1 h2, integral_mul_const, integral_mul_const, mean_pairs, mean_count]

lemma Pulse.double (h : Pulse ν f b) (r : ℝ≥0) :
    cost ν f (r+r) ≤ 2 * cost ν f r + cost ν b r := by
  let μ := poissonMeasure r
  have ha : Measurable (fun p : ℕ × ℕ => p.1+p.2) := by fun_prop
  have hm := Measurable.of_discrete (f := fixed ν f)
  have hi := (h.remainder_cost (r+r)).1
  unfold cost
  rw [← poissonMeasure_conv_poissonMeasure] at hi ⊢
  change Integrable _ ((μ.prod μ).map (fun p => p.1+p.2)) at hi
  change (∫ n, fixed ν f n ∂(μ.prod μ).map (fun p => p.1+p.2)) ≤ _
  rw [integrable_map_measure hm.aestronglyMeasurable ha.aemeasurable] at hi
  rw [integral_map ha.aemeasurable hm.aestronglyMeasurable]
  have hf := (h.remainder_cost r).1
  have hb := (h.spin_cost r).1
  have h1 : Integrable (fun p => fixed ν f p.1 + fixed ν f p.2) (μ.prod μ) :=
    (hf.comp_fst μ).add (hf.comp_snd μ)
  have h2 : Integrable (fun p => (fixed ν b p.1 + fixed ν b p.2)/2) (μ.prod μ) :=
    ((hb.comp_fst μ).add (hb.comp_snd μ)).div_const 2
  refine (integral_mono hi (h1.add h2) (fun p => ?_)).trans_eq ?_
  · simpa using h.fixed_remainder p.1 p.2 zero_lt_one
  · simp only [Pi.add_apply]
    rw [integral_add h1 h2, integral_add (hf.comp_fst μ) (hf.comp_snd μ),
      integral_div, integral_add (hb.comp_fst μ) (hb.comp_snd μ), integral_fun_fst,
      integral_fun_snd, integral_fun_fst, integral_fun_snd]
    simp only [probReal_univ, one_smul, μ]
    ring


/-- Dyadic subdivision of the pulse remainder. Each level is estimated by
the averaged spin cost of one of its subintervals. The last term handles
all pairs left inside a terminal subinterval. -/
theorem Pulse.dyadic (h : Pulse ν f b) (r : ℝ≥0) (k : ℕ) :
    cost ν f r ≤ (r:ℝ)*single ν f +
        ∑ j ∈ range k, (2:ℝ)^j * cost ν b (r/2^(j+1)) +
        (r:ℝ)^2 / 2^k * (single ν b / 2) := by
  have hsum (i : ℕ) :
      cost ν f r ≤ (∑ j ∈ range i, (2:ℝ)^j * cost ν b (r/2^(j+1))) +
        2^i * cost ν f (r/2^i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hd := h.double (r/2^(i+1))
      rw [show r / 2^(i+1) + r / 2^(i+1) = r / 2^i by
        apply NNReal.coe_injective
        push_cast
        rw [pow_succ]
        field_simp
        ring] at hd
      rw [sum_range_succ, pow_succ (2:ℝ)]
      linarith only [ih, mul_le_mul_of_nonneg_left hd (by positivity : (0:ℝ) ≤ 2^i)]
  apply (hsum k).trans
  refine (add_le_add_right (mul_le_mul_of_nonneg_left (h.remainder_cost (r/2^k)).2
    (by positivity : (0:ℝ) ≤ 2^k)) _).trans_eq ?_
  push_cast
  field_simp
  ring

/-- A bound by the observation time times a constant at each dyadic
scale suffices if this constant times the number of levels tends to zero. -/
theorem Pulse.uniform (h : Pulse ν f b) (r : ℝ≥0) (k : ℕ) {B : ℝ}
    (hb : ∀ j ∈ range k, cost ν b (r/2^(j+1)) ≤ B / 2^(j+1)) :
    cost ν f r ≤ (r:ℝ) * single ν f + k*(B/2) +
          (r:ℝ)^2 / 2^k * (single ν b / 2) := by
  apply (h.dyadic r k).trans
  apply add_le_add_left
  apply add_le_add_right
  calc
    _ ≤ ∑ _j ∈ range k, B/2 := by
      refine Finset.sum_le_sum fun j hj => ?_
      refine (mul_le_mul_of_nonneg_left (hb j hj) (by positivity : (0:ℝ) ≤ 2^j)).trans_eq ?_
      rw [pow_succ]
      field_simp
    _ = _ := by simp

end Kpz.ModeExclusion.Poisson

