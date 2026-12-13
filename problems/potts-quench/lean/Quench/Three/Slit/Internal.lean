module

public import Quench.Three.Slit.Observation
public import Quench.Three.Slit.Flux

/-!
# The net contribution along the slit

After summing over all bonds the uncancelled terms along the slit
form a first difference. Its value depends only on the two endpoints.
The rectangular sum can also be written as four exterior readings.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Slit.Chart

open FK

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Grid V} {n : ℤ} (S : Chart G n)

def net :=
  (∑ i ∈ J n, ∑ j ∈ I n, S.horizontalSum i j) + ∑ i ∈ I n, ∑ j ∈ J n, S.verticalSum i j

theorem net_horizontal :
    (∑ i ∈ J n, ∑ j ∈ I n, S.horizontalSum i j) =
      ∑ i ∈ Ico 0 n, (-R * S.prob i 0 + (1+a)*S.prob (i+1) 0) := by
  have hp := S.pos
  have he (i : ℤ) (hi : i ∈ J n) :
      (∑ j ∈ I n, S.horizontalSum i j) =
        if 0 ≤ i then -R * S.prob i 0 + (1+a)*S.prob (i+1) 0 else 0 := by
    rw [sum_eq_single_of_mem 0 S.origin]
    · simp [S.horizontal_sum hi S.origin]
    intro j hj h
    simp [S.horizontal_sum hi hj,h]
  have hs : (J n).filter (fun i => 0 ≤ i) = Ico 0 n := by
    ext i
    simp
    omega
  rw [sum_congr rfl he, ← sum_filter,hs]

theorem net_vertical :
    (∑ i ∈ I n, ∑ j ∈ J n, S.verticalSum i j) =
      ∑ i ∈ Ico 0 n, (b-a)*S.prob (i+1) 0 := by
  have hp := S.pos
  have h₀ : 0 ∈ J n := by rw [mem_J]; omega
  have he (i : ℤ) (hi : i ∈ I n) :
      (∑ j ∈ J n, S.verticalSum i j) = if 0 < i then (b-a)*S.prob i 0 else 0 := by
    rw [sum_eq_single_of_mem 0 h₀]
    · simp [S.vertical_sum hi h₀,deleted]
    intro j hj h
    simp [S.vertical_sum hi hj,deleted,h]
  have hs : (I n).filter (fun i => 0 < i) = Ico (0+1) (n+1) := by
    ext i
    simp
    omega
  rw [sum_congr rfl he, ← sum_filter,hs]
  exact (sum_Ico_add' (fun i => (b-a)*S.prob i 0) 0 n 1).symm

theorem net_internal : S.net = -R + R*S.prob n 0 := by
  rw [net,S.net_horizontal,S.net_vertical,← sum_add_distrib]
  calc
    _ = ∑ i ∈ Ico 0 n, (R*S.prob (i+1) 0 - R*S.prob i 0) := by
      refine sum_congr rfl fun i _ => ?_
      rw [b]
      ring
    _ = _ := by
      rw [telescope S.pos.le (fun i => R * S.prob i 0),S.prob_origin]
      ring

def north (i : ℤ) :=
  S.observation i n (offset n) A i n + S.observation i n (offset n) B (i+1) n

def south (i : ℤ) :=
  S.observation i (-n-1) (offset (-n-1)) C i (-n) +
    S.observation i (-n-1) (offset (-n-1)) D (i+1) (-n)

def west (j : ℤ) :=
  S.observation (-n-1) j (offset j) B (-n) j +
    S.observation (-n-1) j (offset j) D (-n) (j+1)

def east (j : ℤ) :=
  S.observation n j (offset j) A n j + S.observation n j (offset j) C n (j+1)

theorem net_external :
    S.net = (∑ i ∈ J n, (S.north i + S.south i)) - ∑ j ∈ J n, (S.east j + S.west j) := by
  have h := flux S.pos
    (fun i j => S.observation i j (offset j) A i j)
    (fun i j => S.observation i j (offset j) B (i+1) j)
    (fun i j => S.observation i j (offset j) C i (j+1))
    (fun i j => S.observation i j (offset j) D (i+1) (j+1))
  simp only [sub_add_cancel] at h
  exact h

end Quench.Potts.Three.Slit.Chart
