import Gacs.CrossTorus
import Gacs.LogPassage

/-!
# A linear bound on the time to fill a torus

Measure the distance to a cross by the sum of the two forward distances
to its centre. Weight an incorrect site four times as much as each of
its two immediate successors away from the centre. Each incorrect site
that cannot yet update has at least one incorrect neighbour with four
times its weight. Consequently at least half of the total weight is
already available to the overwrite clocks.
-/

open Finset Real

noncomputable section

namespace Gacs.Readout.Square

variable {m : ℕ} [NeZero m]

def distance (i : ZMod m) (x : Cell m) := (i - x.1).val + (-i - x.2).val

def value (i : ZMod m) (x : Cell m) : ℝ := 4 ^ (2*m - distance i x)

def load (i : ZMod m) (b : Bool) (a : Config (Cell m)) (x : Cell m) : ℝ :=
  if a x = b then 0 else value i x

def total (i : ZMod m) (b : Bool) (a : Config (Cell m)) := ∑ x, load i b a x

theorem dist_lt (i : ZMod m) (x : Cell m) : distance i x < 2*m := by
  unfold distance
  have := ZMod.val_lt (i - x.1)
  have := ZMod.val_lt (-i - x.2)
  omega

omit [NeZero m] in
theorem value_bounds (i : ZMod m) (x : Cell m) : 1 ≤ value i x ∧ value i x ≤ 4^(2*m) := by
  exact ⟨one_le_pow₀ (by norm_num),pow_le_pow_right₀ (by norm_num) (Nat.sub_le ..)⟩

omit [NeZero m] in
theorem load_pos (i : ZMod m) (b : Bool) (a : Config (Cell m)) (x : Cell m) :
    0 ≤ load i b a x := by unfold load value; split <;> positivity

theorem total_pos (i : ZMod m) (b : Bool) (a : Config (Cell m)) : 0 ≤ total i b a :=
  sum_nonneg fun _ _ => load_pos ..

theorem total_one (i : ZMod m) (b : Bool) (a : Config (Cell m)) (h : a ≠ ordered m b) :
    1 ≤ total i b a := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h
  change a x ≠ b at hx
  refine le_trans (b := load i b a x) ?_ (single_le_sum (f := load i b a)
    (fun j _ => load_pos _ _ _ j) (mem_univ x))
  rw [load, ite_eq_right hx]
  exact (value_bounds _ _).1

theorem total_le (i : ZMod m) (b : Bool) (a : Config (Cell m)) :
    total i b a ≤ (m:ℝ)^2 * 4^(2*m) := by
  calc
    _ ≤ ∑ _x : Cell m, (4:ℝ)^(2*m) := by
      apply sum_le_sum
      intro x _
      unfold load
      split
      · positivity
      · exact (value_bounds _ _).2
    _ = _ := by simp [Cell,sq]

theorem log_total (i : ZMod m) (b : Bool) (a : Config (Cell m)) :
    4 * Real.log (1 + total i b a) ≤ 36 * m := by
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast NeZero.one_le
  have h₁ : 1 ≤ (m:ℝ)^2 * 4^(2*m) := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hm) (one_le_pow₀ (by norm_num))
  have he := Real.log_le_log (show 0 < 1 + total i b a by linarith [total_pos i b a])
    (show 1 + total i b a ≤ 2 * ((m:ℝ)^2 * 4^(2*m)) by linarith [total_le i b a])
  rw [Real.log_mul (by norm_num) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at he
  push_cast at he
  have hl : Real.log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have hm' := Real.log_le_sub_one_of_pos (by linarith : 0 < (m:ℝ))
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (m:ℝ))]

theorem val_back (hm : 2 ≤ m) {x y : ZMod m} (h : x ≠ y) :
    (y-(x+1)).val + 1 = (y-x).val := by
  have : Fact (1 < m) := ⟨hm⟩
  have h₁ : (y-x).val ≠ 0 := by rw [Ne,ZMod.val_eq_zero,sub_eq_zero]; exact Ne.symm h
  have h₂ : (1:ZMod m).val ≤ (y-x).val := by rw [ZMod.val_one]; omega
  rw [← sub_sub, ZMod.val_sub h₂, ZMod.val_one]
  omega

theorem value_step {x y : Cell m} {i : ZMod m} (he : distance i y + 1 = distance i x) :
    value i y = 4 * value i x := by
  have hh := dist_lt i x
  rw [value,value,show 2*m-distance i y = 2*m-distance i x + 1 by omega, pow_succ']

variable {i : ZMod m} {b : Bool} {a : Config (Cell m)} {x : Cell m}

theorem step_values (hm : 2 ≤ m) (hx : x ∉ arms i) :
    value i (north x) = 4 * value i x ∧ value i (east x) = 4 * value i x := by
  rw [mem_arms,not_or] at hx
  have he := val_back hm hx.1
  have hn := val_back hm hx.2
  constructor <;> apply value_step <;> simp only [distance,north,east] <;> omega


theorem Growing.drop (ha : Growing i b a) (hx : x ∈ active a) :
    total i b a - total i b (write x a) = value i x := by
  rw [total,total, ← sum_sub_distrib, sum_eq_single x]
  · simp [load,ha.was_wrong hx,ha.new_value hx]
  · intro y _ he
    simp [load,write_other he]
  · simp

theorem off (hx : a x ≠ b) (hn : x ∉ active a) :
    a (north x) ≠ b ∨ a (east x) ≠ b := by
  have he : necStepTorus m a x = a x := not_not.mp (mt (active_iff x a).mpr hn)
  by_contra! hg
  have ht : necStepTorus m a x = b := by
    change maj (a x) (a (north x)) (a (east x)) = b
    rw [hg.1,hg.2]
    cases b <;> simp [maj]
  exact hx (he.symm.trans ht)

theorem load_bound (hm : 2 ≤ m) (ha : Growing i b a) (x : Cell m) :
    4 * load i b a x ≤
      4 * (if x ∈ active a then value i x else 0) +
        (load i b a (north x) + load i b a (east x)) := by
  have hu := load_pos i b a (north x)
  have hv := load_pos i b a (east x)
  by_cases hx : x ∈ active a
  · rw [ite_eq_left hx, load,ite_eq_right (ha.was_wrong hx)]
    linarith
  rw [ite_eq_right hx]
  by_cases he : a x = b
  · rw [load,ite_eq_left he]
    linarith
  have hg := step_values hm (show x ∉ arms i from fun h => he (ha.1 x h))
  rw [load,ite_eq_right he]
  rcases off he hx with h|h
  · rw [show load i b a (north x) = 4 * value i x by rw [load, ite_eq_right h,hg.1]]
    linarith
  · rw [show load i b a (east x) = 4 * value i x by rw [load, ite_eq_right h,hg.2]]
    linarith

theorem north_sum (f : Cell m → ℝ) : ∑ x, f (north x) = ∑ x, f x := by
  let e : Equiv.Perm (Cell m) :=
    ⟨north, fun x => (x.1,x.2-1), by intro x; simp [north], by intro x; simp [north]⟩
  exact Equiv.sum_comp e f

theorem east_sum (f : Cell m → ℝ) : ∑ x, f (east x) = ∑ x, f x := by
  let e : Equiv.Perm (Cell m) :=
    ⟨east, fun x => (x.1-1,x.2), by intro x; simp [east], by intro x; simp [east]⟩
  exact Equiv.sum_comp e f

theorem drift (hm : 2 ≤ m) (ha : Growing i b a) :
    total i b a ≤ 2 * ∑ j ∈ active a, (total i b a - total i b (write j a)) := by
  have hh := sum_le_sum (s := univ) (fun j _ => load_bound hm ha j)
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, north_sum, east_sum, ← mul_sum,
    ← sum_filter, show univ.filter (· ∈ active a) = active a by ext; simp] at hh
  rw [sum_congr rfl (show ∀ j ∈ active a, total i b a - total i b (write j a) = value i j
    from fun _ h => ha.drop h)]
  unfold total
  linarith

theorem recover (hm : 2 ≤ m) (i : ZMod m) (b : Bool) :
    (spins m).model.Passage (seed i b) (ordered m b) (36 * m) := by
  apply Model.Passage.mono _ (log_total i b (seed i b))
  refine (spins m).model.log_passage ((spins m).steady (fixed b))
    (Growing i b) (fun a => (wrong b a).card) (total i b)
    (total_pos i b) (total_one i b) (fun _ h _ => drift hm h)
    (fun _ ha _ _ hx => ⟨ha.next hx,ha.smaller hx⟩) _ (grows i b)

end Gacs.Readout.Square
