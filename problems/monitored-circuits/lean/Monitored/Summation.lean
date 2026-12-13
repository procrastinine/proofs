module

public import Monitored.Transfer
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Summing the corrections from all rows

Index the rows backwards. A pattern tells us which bonds have
already been marked. Inserting a pair can raise the cost at each
later step j by an amount d i j, with bounded sum over j.
We charge this total to the new pair when it is inserted.
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Monitored.Row

variable {E : Type*}

def debit (d : ℕ → ℕ → ℝ) (j : ℕ) : Pattern E → ℝ
  | [] => 0
  | none::l => debit d j l
  | some _::l => d l.length j + debit d j l

def reserve (d : ℕ → ℕ → ℝ) (t i : ℕ) (l : Pattern E) :=
  ∑ j ∈ Ico i t, debit d j l

def price (s : Finset E) (l : Pattern E) := (1 / (s.card:ℝ)) ^ active l

def extra : Pick E → ℝ
  | none => 0
  | some _ => 1

def rate (s : Finset E) : Pick E → ℝ
  | none => 1
  | some _ => 1 / (s.card:ℝ)

theorem reserve_step (d : ℕ → ℕ → ℝ) {t i : ℕ} (hi : i < t) (l : Pattern E) :
    reserve d t i l = debit d i l + reserve d t (i+1) l := by
  have he : Ico i t = insert i (Ico (i+1) t) := by ext; simp; omega
  rw [reserve, he, sum_insert (by simp)]
  rfl

theorem price_cons (s : Finset E) (c : Pick E) (l : Pattern E) :
    price s (c::l) = price s l * rate s c := by
  cases c <;> simp [price, active, rate, pow_succ]

theorem price_pos (s : Finset E) (l : Pattern E) : 0 ≤ price s l := by unfold price; positivity

theorem price_empty (s : Finset E) (n : ℕ) :
    price s (List.replicate n none) = 1 := by
  induction n with
  | zero => simp [price, active]
  | succ n ih => rw [List.replicate_succ, price_cons, ih, rate, one_mul]

variable [DecidableEq E] {s : Finset E} {t : ℕ}
    {G : Pattern E → ℝ} {b : ℕ → ℝ} {d : ℕ → ℕ → ℝ}

theorem length_eq {i : ℕ} {l : Pattern E} (hl : l ∈ patterns s i) : l.length = i := by
  induction i generalizing l with
  | zero => simp [patterns] at hl; simp [hl]
  | succ i ih =>
    obtain ⟨c,_,l,hl',rfl⟩ := (mem_iff_cons s i l).mp hl
    rw [List.length_cons, ih hl']

/-- G bounds the joint influence. The local estimate pays for a
factor of exp(1) on each nonempty pair. -/
structure Bounds (s : Finset E) (t : ℕ) (G : Pattern E → ℝ) (b : ℕ → ℝ)
    (d : ℕ → ℕ → ℝ) : Prop where
  pos : ∀ l, 0 ≤ G l
  start : G [] = 1
  empty : G (List.replicate t none) = 1
  total : ∀ i < t, (∑ j ∈ Ico (i+1) t, d i j) ≤ 1
  local_bound : ∀ i < t, ∀ l ∈ patterns s i,
    ∑ c ∈ picks s, rate s c * G (c::l) * exp (extra c) ≤ G l * (1 + b i + debit d i l)

theorem Bounds.reserve_le (h : Bounds s t G b d) {i : ℕ} (hi : i < t)
    {l : Pattern E} (hl : l ∈ patterns s i) (c : Pick E) :
    reserve d t (i+1) (c::l) ≤ extra c + reserve d t (i+1) l := by
  cases c with
  | none => simp [reserve, debit, extra]
  | some e =>
    simp only [reserve, debit, extra, length_eq hl, sum_add_distrib]
    exact add_le_add_left (h.total i hi) _

def partition (s : Finset E) (t : ℕ) (G : Pattern E → ℝ) (d : ℕ → ℕ → ℝ) (i : ℕ) :=
  ∑ l ∈ patterns s i, price s l * G l * exp (reserve d t i l)

theorem Bounds.step (h : Bounds s t G b d) {i : ℕ} (hi : i < t) :
    partition s t G d (i+1) ≤ partition s t G d i * exp (b i) := by
  unfold partition
  rw [sum_patterns, sum_comm, sum_mul]
  refine sum_le_sum fun l hl => ?_
  let R := reserve d t (i+1) l
  calc
    _ ≤ ∑ c ∈ picks s,
        price s l * exp R * (rate s c * G (c::l) * exp (extra c)) := by
      refine sum_le_sum fun c _ => ?_
      apply (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (h.reserve_le hi hl c))
        (mul_nonneg (price_pos _ _) (h.pos _))).trans_eq
      rw [price_cons, exp_add]
      unfold R
      ring
    _ ≤ price s l * exp R * (G l * (1 + b i + debit d i l)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (h.local_bound i hi l hl) (mul_nonneg (price_pos _ _)
        (exp_pos _).le)
    _ ≤ price s l * exp R * (G l * exp (debit d i l + b i)) := by
      have he : 1 + b i + debit d i l ≤ exp (debit d i l + b i) := by
        linarith [add_one_le_exp (debit d i l + b i)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (h.pos l))
        (mul_nonneg (price_pos _ _) (exp_pos _).le)
    _ = _ := by
      rw [reserve_step d hi l, exp_add, exp_add]
      unfold R
      ring

theorem Bounds.sum (h : Bounds s t G b d) :
    ∑ l ∈ patterns s t, price s l * G l ≤ exp (∑ i ∈ range t, b i) := by
  have he (i : ℕ) (hi : i ≤ t) :
      partition s t G d i ≤ exp (∑ j ∈ range i, b j) := by
    induction i with
    | zero => simp [partition, price, active, patterns, h.start, reserve, debit]
    | succ i ih =>
      rw [sum_range_succ, exp_add]
      exact (h.step hi).trans (mul_le_mul_of_nonneg_right (ih (by omega)) (exp_pos _).le)
  simpa [partition, reserve] using he t le_rfl

/-- A finite schedule estimate with only the geometric inputs left. -/
theorem Bounds.schedule {L : List (Layer s)} (h : Bounds s L.length G b d)
    {f : Config E → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (hJ : ∀ l ∈ patterns s L.length, influence L l f ≤ G l) :
    |scheduled L f - product L f| ≤ exp (∑ j ∈ range L.length, b j) - 1 := by
  apply (transfer L hf).trans
  calc
    _ ≤ ∑ l ∈ (patterns s L.length).erase (List.replicate L.length none), price s l * G l :=
      sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (hJ l (mem_erase.mp hl).2) (price_pos s l)
    _ ≤ _ := by
      rw [sum_erase_eq_sub (none_pattern s _), price_empty, h.empty, mul_one]
      exact sub_le_sub h.sum le_rfl

end Monitored.Row
