module

public import Monitored.Patterns

/-!
# From row identities to a bound for the whole schedule

The only probabilities in the error bound are computed under
independent bonds. In particular, no conditional arm estimate
is required for a row subject to a budget.
-/

@[expose] public section
noncomputable section

open Finset

namespace Monitored.Row

variable {E : Type*} [DecidableEq E] {s : Finset E}

theorem Layer.sub (a : Layer s) (f g : Finset E → ℝ) :
    a.actual (fun t => f t - g t) = a.actual f - a.actual g := by
  have he (i j : E) :
      (fun t : Finset E => a.d t.card * change j (change i (fun t => f t - g t)) t) =
      fun t => a.d t.card * change j (change i f) t - a.d t.card * change j (change i g) t := by
    ext
    simp only [change]
    ring
  simp only [actual, correction, he, independent_sub, sum_sub_distrib]
  ring

def scheduled : List (Layer s) → (Config E → ℝ) → ℝ
  | [], f => f []
  | a::L, f => a.actual (fun t => scheduled L (fun x => f (t::x)))

def product : List (Layer s) → (Config E → ℝ) → ℝ
  | [], f => f []
  | a::L, f => independent s a.p (fun t => product L (fun x => f (t::x)))

theorem scheduled_sub (L : List (Layer s)) (f g : Config E → ℝ) :
    scheduled L (fun x => f x - g x) = scheduled L f - scheduled L g := by
  induction L generalizing f g with
  | nil => rfl
  | cons a L ih => simp only [scheduled, ih, Layer.sub]

theorem scheduled_test (L : List (Layer s)) (f : Config E → ℝ) (c : Pick E) (t : Finset E) :
    test c t (fun u => scheduled L (fun x => f (u::x))) = scheduled L (reduce c t f) := by
  rcases c with _ | ⟨i,j⟩
  · rfl
  · unfold reduce
    simp only [test, change, scheduled_sub]

omit [DecidableEq E] in
theorem product_bound (L : List (Layer s)) {f g : Config E → ℝ} (h : ∀ x, (∀ t ∈ x, t ⊆ s) → |f x| ≤ g x) :
    |product L f| ≤ product L g := by
  induction L generalizing f g with
  | nil => exact h [] (by simp)
  | cons a L ih =>
    simp only [product]
    apply independent_bound _ a.nonneg a.le_one
    intro t ht
    refine ih fun x hx => h (t::x) ?_
    simpa using And.intro (mem_powerset.mp ht) hx

omit [DecidableEq E] in
theorem product_const_mul (L : List (Layer s)) (a : ℝ) (f : Config E → ℝ) :
    product L (fun x => a * f x) = a * product L f := by
  induction L generalizing f with
  | nil => rfl
  | cons b L ih => simp only [product, ih, independent_mul]

omit [DecidableEq E] in
theorem product_const (L : List (Layer s)) (z : ℝ) : product L (fun _ => z) = z := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [product, ih, independent_const s a.nonneg a.le_one]

def term : List (Layer s) → Pattern E → (Config E → ℝ) → ℝ
  | [], _, f => f []
  | _::_, [], _ => 0
  | a::L, c::l, f => independent s a.p (fun t => a.coeff c t * term L l (reduce c t f))

theorem term_none (L : List (Layer s)) (f : Config E → ℝ) :
    term L (List.replicate L.length none) f = product L f := by
  induction L generalizing f with
  | nil => rfl
  | cons a L ih =>
    rw [List.length_cons, List.replicate_succ, term, product]
    simp only [Layer.coeff, one_mul, ih]
    rfl

theorem schedule_expansion (L : List (Layer s)) (f : Config E → ℝ) :
    scheduled L f = ∑ l ∈ patterns s L.length, term L l f := by
  induction L generalizing f with
  | nil => simp [patterns, scheduled, term]
  | cons a L ih =>
    rw [List.length_cons, sum_patterns, scheduled, a.expansion]
    refine sum_congr rfl fun c _ => ?_
    simp only [scheduled_test]
    simp only [ih, mul_sum, term]
    exact independent_sum _ _ _ (fun l t => a.coeff c t * term L l (reduce c t f))

def multipliers (L : List (Layer s)) (l : Pattern E) (x : Config E) : ℝ :=
  match L,l with
  | [], _ => 1
  | _::_, [] => 0
  | a::L, c::l => a.coeff c (x.headD ∅) * multipliers L l x.tail

theorem term_eq (L : List (Layer s)) (l : Pattern E) (hl : l ∈ patterns s L.length)
    (f : Config E → ℝ) :
    term L l f = product L (fun x => multipliers L l x * mixed l f x) := by
  induction L generalizing l f with
  | nil =>
    simp [patterns] at hl
    simp [hl, term, multipliers, product, mixed]
  | cons a L ih =>
    obtain ⟨c,_,l,hl',rfl⟩ := (mem_iff_cons s L.length l).mp hl
    rw [term, product]
    simp only [multipliers, mixed, List.headD_cons, List.tail_cons, ih l hl', mul_assoc,
      product_const_mul]

theorem multiplier_bound (L : List (Layer s)) (l : Pattern E) (hl : l ∈ patterns s L.length)
    (x : Config E) (hx : ∀ t ∈ x, t ⊆ s) :
    |multipliers L l x| ≤ (1 / (4 * s.card : ℝ)) ^ active l := by
  induction L generalizing l x with
  | nil =>
    simp [patterns] at hl
    simp [hl, multipliers, active]
  | cons a L ih =>
    obtain ⟨c,hc,l,rfl',rfl⟩ := (mem_iff_cons s L.length l).mp hl
    have ht : x.headD ∅ ∈ s.powerset := by
      cases x with
      | nil => simp
      | cons u v => exact mem_powerset.mpr (hx _ (by simp))
    have hb := mul_le_mul (a.coeff_bound c hc _ ht)
      (ih l rfl' x.tail (fun t hu => hx t (List.mem_of_mem_tail hu))) (abs_nonneg _) (by
        split <;> positivity)
    rw [multipliers, abs_mul]
    rcases c with _ | ⟨i,j⟩
    · simpa [active] using hb
    · simpa [active, pow_succ', show (some (i,j) : Pick E) ≠ none by simp] using hb

def influence (L : List (Layer s)) (l : Pattern E) (f : Config E → ℝ) :=
  product L fun x => flag (joint l x f)

theorem term_bound (L : List (Layer s)) (l : Pattern E) (hl : l ∈ patterns s L.length)
    {f : Config E → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    |term L l f| ≤ (1 / (s.card : ℝ)) ^ active l * influence L l f := by
  rw [term_eq _ _ hl, influence, ← product_const_mul]
  apply product_bound
  intro x hx
  by_cases h : mixed l f x = 0
  · rw [h, mul_zero, abs_zero]
    exact mul_nonneg (by positivity) (flag_nonneg _)
  rw [abs_mul, flag_true (mixed_joint l x h), mul_one]
  refine (mul_le_mul (multiplier_bound L l hl x hx) (mixed_bound _ _ hf)
    (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_one, ← mul_pow, show (1 / (4 * s.card : ℝ)) * 4 = 1 / (s.card : ℝ) by
    simp only [one_div, mul_inv_rev]
    rw [mul_assoc, inv_mul_cancel₀ (by norm_num), mul_one]]

/-- Only the nonempty patterns contribute to the discrepancy. -/
theorem transfer (L : List (Layer s)) {f : Config E → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    |scheduled L f - product L f| ≤
      ∑ l ∈ (patterns s L.length).erase (List.replicate L.length none),
        (1 / (s.card : ℝ)) ^ active l * influence L l f := by
  rw [schedule_expansion, ← term_none, ← sum_erase_eq_sub (none_pattern s L.length)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l hl => ?_)
  exact term_bound L l (mem_erase.mp hl).2 hf

end Monitored.Row
