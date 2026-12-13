module

public import Monitored.Cylinder

/-!
# Uniform likelihood moments for extensive systems with small parameter shifts
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Monitored.Row

namespace Cylinder

/-- Relative changes of the probabilities of both outcomes of one bit. -/
structure Shift (p q u : ℝ) : Prop where
  pos : 0 < p
  lt : p < 1
  nonneg : 0 ≤ q
  le_one : q ≤ 1
  up : |q/p - 1| ≤ u
  down : |(1-q)/(1-p) - 1| ≤ u

namespace Shift

variable {p q u : ℝ}

def moment (p q : ℝ) (k : ℕ) :=
  p * (q/p)^k + (1-p) * ((1-q)/(1-p))^k

variable (h : Shift p q u)

include h

theorem one : moment p q 1 = 1 := by
  have hp := h.pos.ne'
  have hp' := (sub_pos.mpr h.lt).ne'
  rw [moment,pow_one,pow_one,mul_div_cancel₀ _ hp,mul_div_cancel₀ _ hp']
  ring

theorem moment_nonneg (k : ℕ) : 0 ≤ moment p q k := by
  have hp := h.pos
  have hq := h.nonneg
  have hp' := sub_pos.mpr h.lt
  have hq' := sub_nonneg.mpr h.le_one
  unfold moment
  positivity

theorem second (k : ℕ) :
    0 ≤ moment p q (k+2) - 2 * moment p q (k+1) + moment p q k ∧
    moment p q (k+2) - 2 * moment p q (k+1) + moment p q k ≤ u^2 * moment p q k := by
  have hp := h.pos
  have hq := h.nonneg
  have hp' := sub_pos.mpr h.lt
  have hq' := sub_nonneg.mpr h.le_one
  have h1 := pow_le_pow_left₀ (abs_nonneg _) h.up 2
  have h0 := pow_le_pow_left₀ (abs_nonneg _) h.down 2
  rw [sq_abs] at h1 h0
  let a := p * (q/p)^k
  let b := (1-p) * ((1-q)/(1-p))^k
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hx : moment p q (k+2) - 2 * moment p q (k+1) + moment p q k =
      a * (q/p - 1)^2 + b * ((1-q)/(1-p) - 1)^2 := by
    simp only [a,b,moment,pow_succ]
    ring
  rw [hx]
  constructor
  · positivity
  · change _ ≤ u^2 * (a + b)
    linarith only [mul_le_mul_of_nonneg_left h1 ha,mul_le_mul_of_nonneg_left h0 hb]

theorem first (k : ℕ) : 0 ≤ moment p q (k+1) - moment p q k ∧
    moment p q (k+1) - moment p q k ≤ k * u^2 * moment p q k := by
  induction k with
  | zero => rw [h.one]; simp [moment]
  | succ k ih =>
    have he := h.second k
    have hm := mul_nonneg (show 0 ≤ ((k:ℝ)+1) * u^2 by positivity) ih.1
    push_cast
    constructor <;> linarith

theorem gaussian (k : ℕ) : moment p q k ≤ exp ((k:ℝ)^2 * u^2) := by
  induction k with
  | zero => simp [moment]
  | succ k ih =>
    calc
      _ ≤ (k * u^2 + 1) * moment p q k := by linarith only [(h.first k).2]
      _ ≤ exp (k * u^2) * exp ((k:ℝ)^2 * u^2) :=
        mul_le_mul (add_one_le_exp _) ih (h.moment_nonneg _) (exp_pos _).le
      _ ≤ _ := by
        rw [← exp_add, exp_le_exp]
        push_cast
        linarith only [mul_nonneg (show 0 ≤ (k:ℝ)+1 by positivity) (sq_nonneg u)]

end Shift

def odds (n : ℕ) (p q : ℝ) (t : Finset ℕ) :=
  (q/p)^t.card * ((1-q)/(1-p))^(n-t.card)

variable {p q u : ℝ} (h : Shift p q u)

theorem odds_moment (n : ℕ) (p q : ℝ) (k : ℕ) :
    independent (range n) p (fun x => odds n p q x ^ k) =
      (Shift.moment p q k)^n := by
  rw [independent,Shift.moment]
  conv_rhs => rw [← card_range n, ← sum_pow_mul_eq_add_pow]
  apply sum_congr rfl
  intro t _
  simp only [odds,mul_pow,← pow_mul,card_range]
  rw [Nat.mul_comm t.card k,Nat.mul_comm (n-t.card) k]
  ring

include h in
theorem odds_nonneg (n : ℕ) (t : Finset ℕ) : 0 ≤ odds n p q t := by
  have hp := h.pos
  have hq := h.nonneg
  have hp' := sub_pos.mpr h.lt
  have hq' := sub_nonneg.mpr h.le_one
  unfold odds
  positivity

include h in
theorem odds_eval (n : ℕ) (f : Finset ℕ → ℝ) :
    independent (range n) p (fun t => odds n p q t * f t) =
      independent (range n) q f := by
  have hp := h.pos.ne'
  have hp' := (sub_pos.mpr h.lt).ne'
  apply sum_congr rfl
  intro t _
  simp only [odds,card_range,div_pow]
  field_simp

theorem independent_scale (n : ℕ) (p c : ℝ) (f : Finset ℕ → ℝ) :
    independent (range n) p (fun t => f t * c) =
      independent (range n) p f * c := by
  simp only [independent, sum_mul, mul_assoc]

theorem independent_order (n : ℕ) {f g : Finset ℕ → ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hle : ∀ t, f t ≤ g t) :
    independent (range n) p f ≤ independent (range n) p g := by
  apply sum_le_sum
  intro t _
  exact mul_le_mul_of_nonneg_left (hle t) (mul_nonneg (pow_nonneg hp _)
    (pow_nonneg (sub_nonneg.mpr hp') _))

theorem independent_plus (n : ℕ) (p : ℝ) (f g : Finset ℕ → ℝ) :
    independent (range n) p (fun t => f t + g t) =
      independent (range n) p f + independent (range n) p g := by
  simp only [independent,mul_add,sum_add_distrib]

/-- Independent percolation at prescribed horizontal and vertical probabilities. -/
def plane (n : ℕ) (p r : ℝ) : ℕ → (Config ℕ → ℝ) → ℝ
  | 0, f => f []
  | t+1, f => independent (range n) p fun g =>
      independent (range n) r fun v => plane n p r t fun x => f (g::v::x)

theorem matched (n k m t : ℕ) (f : Config ℕ → ℝ) :
    independentLaw n k m t f = plane n (1 - (1 - 1/(n:ℝ))^k) (m/(n:ℝ)) t f := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih => simp only [independentLaw,ih,plane]

theorem plane_order {r : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (n t : ℕ) {f g : Config ℕ → ℝ} (hle : ∀ x, f x ≤ g x) :
    plane n p r t f ≤ plane n p r t g := by
  induction t generalizing f g with
  | zero => exact hle []
  | succ t ih =>
    rw [plane,plane]
    exact independent_order n hp hp' fun _ => independent_order n hr hr' fun _ => ih fun _ => hle _

theorem plane_plus (n t : ℕ) (p r : ℝ) (f g : Config ℕ → ℝ) :
    plane n p r t (fun x => f x + g x) = plane n p r t f + plane n p r t g := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih => simp only [plane,ih,independent_plus]

theorem plane_scale (n t : ℕ) (p r c : ℝ) (f : Config ℕ → ℝ) :
    plane n p r t (fun x => c * f x) = c * plane n p r t f := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih => simp only [plane,ih,independent_mul]

theorem plane_const {r : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (n t : ℕ) (c : ℝ) : plane n p r t (fun _ => c) = c := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [plane,ih,independent_const _ hp hp',independent_const _ hr hr']

def tilt (n : ℕ) (p r q s : ℝ) : Config ℕ → ℝ
  | [] => 1
  | [_] => 1
  | g::v::x => odds n p q g * (odds n r s v * tilt n p r q s x)

variable {r s : ℝ} (h' : Shift r s u)

include h h' in
theorem tilt_nonneg (n : ℕ) (x : Config ℕ) : 0 ≤ tilt n p r q s x := by
  induction x using tilt.induct with
  | case1 => simp [tilt]
  | case2 => simp [tilt]
  | case3 g v x ih =>
    rw [tilt]
    exact mul_nonneg (odds_nonneg h n g) (mul_nonneg (odds_nonneg h' n v) ih)

include h h' in
theorem tilt_eval (n t : ℕ) (f : Config ℕ → ℝ) :
    plane n p r t (fun x => tilt n p r q s x * f x) = plane n q s t f := by
  induction t generalizing f with
  | zero => simp [plane,tilt]
  | succ t ih =>
    rw [plane,plane]
    have he (g v) : plane n p r t (fun x => tilt n p r q s (g::v::x) * f (g::v::x)) =
        odds n p q g * (odds n r s v * plane n q s t fun x => f (g::v::x)) := by
      simp only [tilt,mul_assoc,plane_scale,ih]
    simp only [he,independent_mul,odds_eval h',odds_eval h]

theorem tilt_moment (n t k : ℕ) (p r q s : ℝ) :
    plane n p r t (fun x => tilt n p r q s x ^ k) =
      (Shift.moment p q k ^ n * Shift.moment r s k ^ n)^t := by
  induction t with
  | zero => simp [plane,tilt]
  | succ t ih =>
    rw [plane]
    simp only [tilt,mul_pow,plane_scale,ih,independent_mul,independent_scale,odds_moment]
    ring

include h h' in
theorem tilt_bound (n t k : ℕ) :
    plane n p r t (fun x => tilt n p r q s x ^ k) ≤ exp (2*n*t*(k:ℝ)^2*u^2) := by
  rw [tilt_moment]
  have hs := h.moment_nonneg k
  have ht := h'.moment_nonneg k
  calc
    _ ≤ (exp ((k:ℝ)^2*u^2)^n * exp ((k:ℝ)^2*u^2)^n)^t :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul (pow_le_pow_left₀ hs (h.gaussian k) n)
          (pow_le_pow_left₀ ht (h'.gaussian k) n) (by positivity) (by positivity)) t
    _ = _ := by rw [← exp_nat_mul,← exp_add,← exp_nat_mul]; congr 1; ring

include h h' in
/-- A moment cutoff estimate in either direction. -/
theorem compare_plane (n t k : ℕ) {a : ℝ} (ha : 0 < a)
    (f : Config ℕ → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    plane n q s t f ≤ a * plane n p r t f +
      (a^k)⁻¹ * exp (2*n*t*((k:ℝ)+1)^2*u^2) := by
  have hh (x) : tilt n p r q s x * f x ≤
      a * f x + (a^k)⁻¹ * (tilt n p r q s x)^(k+1) := by
    have ht := tilt_nonneg h h' n x
    rcases le_total (tilt n p r q s x) a with hu|hu
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right hu (hf x).1) (by positivity)
    · apply le_add_of_nonneg_of_le (mul_nonneg ha.le (hf x).1)
      refine (mul_le_of_le_one_right ht (hf x).2).trans ?_
      rw [le_inv_mul_iff₀ (by positivity),pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hu k) ht
  rw [← tilt_eval h h']
  refine (plane_order h.pos.le h.lt.le h'.pos.le h'.lt.le n t hh).trans ?_
  rw [plane_plus,plane_scale,plane_scale]
  apply add_le_add (le_refl _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa using tilt_bound h h' n t (k+1)

end Cylinder

end Monitored.Row
