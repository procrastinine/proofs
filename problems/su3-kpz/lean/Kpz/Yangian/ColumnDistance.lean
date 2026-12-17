import Kpz.Yangian.Coordinates

/-!
# Two-column weights and single-coordinate steps

For two weakly ordered columns, the distance in the sum of their
indicator vectors is the sum of the individual distances. Thus a
root step of ℓ¹-length at most two and opposite swap parities forces
a change in just one of the two symplectic coordinates.
-/

open Finset

namespace Kpz.Yangian

namespace Columns

def box (a t : ℕ) := if t < a then 1 else 0

def row (u v t : ℕ) := box (u-v) t + box (u+v) t

def distance (a b : ℕ) := a - b + (b-a)

lemma count {a n : ℕ} (ha : a ≤ n) :
    ∑ t ∈ Finset.range n, box a t = a := by
  rw [← Finset.sum_subset (Finset.range_mono ha) (f := box a) ?_]
  · rw [Finset.sum_congr rfl (g := fun _ => 1) ?_]
    · simp
    intro t ht
    simp [box,Finset.mem_range.mp ht]
  intro t _ ht
  simp [box,show ¬ t < a from mt Finset.mem_range.mpr ht]

lemma column_distance {a b n : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    ∑ t ∈ Finset.range n, distance (box a t) (box b t) = distance a b := by
  rcases le_total a b with h | h
  · have he (t : ℕ) : distance (box a t) (box b t) + box a t = box b t := by
      unfold distance box
      split_ifs <;> omega
    have hh := Finset.sum_congr (s₁ := Finset.range n) rfl (fun t _ => he t)
    rw [Finset.sum_add_distrib,count ha,count hb] at hh
    unfold distance at *
    omega
  have he (t : ℕ) : distance (box a t) (box b t) + box b t = box a t := by
    unfold distance box
    split_ifs <;> omega
  have hh := Finset.sum_congr (s₁ := Finset.range n) rfl (fun t _ => he t)
  rw [Finset.sum_add_distrib,count hb,count ha] at hh
  unfold distance at *
  omega

theorem total_distance {u v x y n : ℕ} (hu : u+v ≤ n) (hx : x+y ≤ n) :
    ∑ t ∈ Finset.range n, distance (row u v t) (row x y t) =
      distance (u-v) (x-y) + distance (u+v) (x+y) := by
  have he (t : ℕ) : distance (row u v t) (row x y t) =
      distance (box (u-v) t) (box (x-y) t) + distance (box (u+v) t) (box (x+y) t) := by
    unfold row distance box
    split_ifs <;> omega
  simp only [he,Finset.sum_add_distrib]
  rw [column_distance (show u-v ≤ n by omega) (show x-y ≤ n by omega),column_distance hu hx]

theorem distance_eq {u v x y n : ℕ} (hu : u+v ≤ n) (hx : x+y ≤ n)
    (hv : v ≤ u) (hy : y ≤ x) :
    ∑ t ∈ Finset.range n, distance (row u v t) (row x y t) =
      2 * max (distance u x) (distance v y) := by
  rw [total_distance hu hx]
  unfold distance
  omega

theorem single_step {u v x y n r : ℕ} (hu : u+v ≤ n) (hx : x+y ≤ n)
    (hv : v ≤ u) (hy : y ≤ x) (hur : u ≤ r) (hxr : x ≤ r)
    (hd : ∑ t ∈ Finset.range n, distance (row u v t) (row x y t) ≤ 2)
    (hp : (r-u+v) % 2 ≠ (r-x+y) % 2) :
    (u = x+1 ∧ v = y) ∨ (x = u+1 ∧ v = y) ∨
    (u = x ∧ v = y+1) ∨ (u = x ∧ y = v+1) := by
  rw [distance_eq hu hx hv hy] at hd
  unfold distance at hd
  omega

end Columns

end Kpz.Yangian
