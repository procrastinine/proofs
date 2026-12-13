module

public import Quench.Matrices.GramShorten

/-!
# Second moments in a time window

We average over both endpoints of the observation interval. Their
nonnegative integer distance is used for the inner power, leaving
the complementary power for shortening. This includes both endpoints
coincident at a single time.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Heat

open Matrix

variable {j n m : ℕ}

def intervalMean (j : ℕ) (x : Fin j → ℝ) := (j:ℝ)⁻¹ * ∑ a, x a

theorem intervalMean_mono {x y : Fin j → ℝ} (h : ∀ a, x a ≤ y a) :
    intervalMean j x ≤ intervalMean j y :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => h a) (by positivity)

theorem intervalMean_ext {x y : Fin j → ℝ} (h : ∀ a, x a = y a) :
    intervalMean j x = intervalMean j y := congrArg (intervalMean j) (funext h)

theorem intervalMean_const [NeZero j] (r : ℝ) : intervalMean j (fun _ => r) = r := by
  simp only [intervalMean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne j)), one_mul]

theorem intervalMean_mul (x : Fin j → ℝ) (r : ℝ) :
    intervalMean j (fun a => x a * r) = intervalMean j x * r := by
  rw [intervalMean, intervalMean, ← Finset.sum_mul, mul_assoc]

theorem mul_intervalMean (r : ℝ) (x : Fin j → ℝ) :
    intervalMean j (fun a => r * x a) = r * intervalMean j x := by
  rw [intervalMean, intervalMean, ← Finset.mul_sum, mul_left_comm]

theorem intervalMean_add (x y : Fin j → ℝ) :
    intervalMean j (fun a => x a + y a) = intervalMean j x + intervalMean j y := by
  rw [intervalMean, intervalMean, intervalMean, sum_add_distrib, mul_add]

theorem intervalMean_comm (x : Fin j → Fin n → ℝ) :
    intervalMean j (fun a => intervalMean n (x a)) =
      intervalMean n (fun b => intervalMean j (fun a => x a b)) := by
  simp only [intervalMean, ← Finset.mul_sum]
  rw [sum_comm, mul_left_comm]

theorem intervalMean_sum {X : Type*} [Fintype X] (x : Fin j → X → ℝ) :
    intervalMean j (fun a => ∑ i, x a i) = ∑ i, intervalMean j (fun a => x a i) := by
  simp only [intervalMean, ← Finset.mul_sum]
  rw [sum_comm]

def distance (a b : Fin j) := (a.val-b.val)+(b.val-a.val)

theorem distance_lt (a b : Fin j) : distance a b < j := by
  unfold distance
  omega

def window (j m : ℕ) (w : ℕ → ℕ → ℝ) :=
  intervalMean j fun a => intervalMean j fun b => w (distance a b) (m-distance a b)

theorem window_nonneg {w : ℕ → ℕ → ℝ} (h : ∀ t l, 0 ≤ w t l) (j m : ℕ) :
    0 ≤ window j m w := by
  unfold window intervalMean
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ =>
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => h _ _))

theorem window_add (j m : ℕ) (w v : ℕ → ℕ → ℝ) :
    window j m (fun t l => w t l + v t l) = window j m w + window j m v := by
  simp only [window, intervalMean_add]

theorem window_shorten {w : ℕ → ℕ → ℝ} {B : ℝ}
    (h : ∀ (t : ℕ) {l k : ℕ}, k ≤ l → w t l ≤ B^(l-k) * w t k)
    (hj : j ≤ n) (hn : n ≤ m) : window j m w ≤ B^(m-n) * window j n w := by
  unfold window
  rw [← mul_intervalMean]
  refine intervalMean_mono fun a => ?_
  rw [← mul_intervalMean]
  refine intervalMean_mono fun b => ?_
  have hd := distance_lt a b
  have he := h (distance a b) (Nat.sub_le_sub_right hn (distance a b))
  rwa [show m-distance a b-(n-distance a b) = m-n by omega] at he

variable {X : Type*} [Fintype X] [DecidableEq X] {A : Matrix X X ℝ}

def block (A : Matrix X X ℝ) (f : X → ℝ) (j m : ℕ) := window j m (spinWord A f f)

namespace Gram

variable (h : Gram A) {B : ℝ}

include h in
theorem block_nonneg (f : X → ℝ) (j m : ℕ) : 0 ≤ block A f j m := by
  apply window_nonneg
  intro t l
  rw [← h.part_univ]
  exact h.part_nonneg _ _ _ _ _

theorem block_shorten (hB : ∀ i, h.root i ≤ B)
    (f : X → ℝ) (hj : j ≤ n) (hn : n ≤ m) :
    block A f j m ≤ B^(m-n) * block A f j n :=
  window_shorten (fun t => h.shorten hB f t) hj hn

theorem window_part_le (s u : Finset X) (f : X → ℝ) (j m : ℕ) :
    window j m (h.part s u f) ≤ block A f j m :=
  intervalMean_mono fun _ => intervalMean_mono fun _ => h.part_le s u f _ _

theorem window_part_shorten {s : Finset X} (u : Finset X)
    (hB : ∀ i ∈ s, h.root i ≤ B) (f : X → ℝ) (hj : j ≤ n) (hn : n ≤ m) :
    window j m (h.part s u f) ≤ B^(m-n) * window j n (h.part s u f) :=
  window_shorten (fun t => h.part_shorten u hB f t) hj hn

theorem block_split {p : X} {f : X → ℝ} (hc : h.entry f p p = 0) (j m : ℕ) :
    block A f j m =
      window j m (h.part {p} (univ.erase p) f) +
      window j m (h.part (univ.erase p) {p} f) +
      window j m (h.part (univ.erase p) (univ.erase p) f) := by
  rw [block, ← window_add, ← window_add]
  exact congrArg (window j m) (funext fun t => funext fun l => h.centred_split hc t l)

end Gram

end Quench.Heat
