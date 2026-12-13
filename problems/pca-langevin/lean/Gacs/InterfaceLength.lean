import Gacs.CrossIncidence
import Gacs.PoissonFlow

/-!
# An activity bound for the measured square torus

Count directed bonds to the north and east with unequal endpoints.
Whenever a site changes, two outgoing disagreements are removed and
at most two incoming ones can be created.
-/

open Finset

noncomputable section

namespace Gacs.Readout.Square

variable {m : ℕ} [NeZero m]

def diff (a b : Bool) : ℝ := if a = b then 0 else 1

theorem diff_nn (a b : Bool) : 0 ≤ diff a b := by unfold diff; split <;> norm_num

theorem diff_tri (a b c : Bool) : diff a c ≤ diff a b + diff b c := by
  cases a <;> cases b <;> cases c <;> norm_num [diff]

def dist (a b : Config (Cell m)) : ℝ := ∑ x, diff (a x) (b x)

def edges (a : Config (Cell m)) (x : Cell m) : ℝ :=
  diff (a x) (a (north x)) + diff (a x) (a (east x))

def perimeter (a : Config (Cell m)) : ℝ := ∑ x, edges a x

theorem north_sum (g : Cell m → ℝ) : (∑ x, g (north x)) = ∑ x, g x := by
  refine Fintype.sum_equiv (Equiv.addRight (0,1)) _ _ ?_
  rintro ⟨i,j⟩
  simp [north]

theorem east_sum (g : Cell m → ℝ) : (∑ x, g (east x)) = ∑ x, g x := by
  refine Fintype.sum_equiv (Equiv.addRight (1,0)) _ _ ?_
  rintro ⟨i,j⟩
  simp [east]

theorem dist_tri (a b c : Config (Cell m)) : dist a c ≤ dist a b + dist b c := by
  unfold dist
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => diff_tri _ _ _

theorem dist_flip (a : Config (Cell m)) (i : ZMod m) :
    dist ((spins m).model.flip i a) a ≤ 2 * (m:ℝ) := by
  have he (x : Cell m) : diff ((spins m).model.flip i a x) (a x) =
      if x ∈ arms i then 1 else 0 := by
    change diff ((spins m).flip i a x) (a x) = _
    by_cases hx : x ∈ arms i <;> simp [diff,Spins.flip,spins,hx]
  unfold dist
  simp_rw [he,sum_boole,filter_mem_eq_inter,univ_inter]
  exact_mod_cast arms_bound i

theorem dist_write (a : Config (Cell m)) (j : Cell m) :
    dist (write j a) a ≤ 1 := by
  unfold dist
  rw [sum_eq_single j]
  · unfold diff; split <;> norm_num
  · intro i _ hij
    simp [write_other hij, diff]
  · simp

omit [NeZero m] in
theorem edge_move (a b : Config (Cell m)) (x : Cell m) :
    edges b x ≤ edges a x + 2 * diff (b x) (a x) +
      diff (b (north x)) (a (north x)) + diff (b (east x)) (a (east x)) := by
  have ht (y : Cell m) : diff (b x) (b y) ≤
      diff (a x) (a y) + diff (b x) (a x) + diff (b y) (a y) := by
    have hs : diff (a y) (b y) = diff (b y) (a y) := by simp [diff,eq_comm]
    linarith [diff_tri (b x) (a x) (b y),diff_tri (a x) (a y) (b y)]
  unfold edges
  linarith [ht (north x),ht (east x)]

theorem perimeter_move (a b : Config (Cell m)) :
    perimeter b - perimeter a ≤ 4 * dist b a := by
  let g := fun x => diff (b x) (a x)
  have he := sum_le_sum (s := univ) fun x _ => edge_move a b x
  simp only [sum_add_distrib,← mul_sum] at he
  unfold perimeter dist
  linarith [north_sum g,east_sum g]

theorem rate_maj (b n e : Bool) (h : maj b n e ≠ b) : maj b n e = n ∧ maj b n e = e := by
  cases b <;> cases n <;> cases e <;> simp_all [maj]

theorem active_edges (a : Config (Cell m)) (j : Cell m) (h : write j a ≠ a) :
    edges a j = 2 ∧ edges (write j a) j = 0 := by
  have hn := (active_iff _ _).mp ((mem_active _ _).mpr h)
  change maj (a j) (a (north j)) (a (east j)) ≠ a j at hn
  obtain ⟨h₁,h₂⟩ := rate_maj _ _ _ hn
  have ha : a j ≠ a (north j) := fun h => hn (h₁.trans h.symm)
  have hb : a j ≠ a (east j) := fun h => hn (h₂.trans h.symm)
  have h₃ : north j ≠ j := fun h => ha (by rw [h])
  have h₄ : east j ≠ j := fun h => hb (by rw [h])
  have hz : write j a j = maj (a j) (a (north j)) (a (east j)) := write_same j a
  constructor
  · norm_num [edges,diff,ha,hb]
  · simp [edges,write_other h₃,write_other h₄,hz,diff,h₂]
    exact h₂.symm.trans h₁

theorem edge_write (a : Config (Cell m)) (j x : Cell m) :
    edges (write j a) x ≤ edges a x - 2 * diff (write j a x) (a x) +
      diff (write j a (north x)) (a (north x)) + diff (write j a (east x)) (a (east x)) := by
  have hm := edge_move a (write j a) x
  by_cases he : write j a x = a x
  · simpa [diff,he] using hm
  have hx : x = j := by by_contra hn; exact he (write_other hn _)
  subst x
  have he' : write j a ≠ a := by intro h; exact he (congrFun h _)
  obtain ⟨h₁,h₂⟩ := active_edges a j he'
  rw [h₁,h₂,show diff (write j a j) (a j) = 1 by simp [diff,he]]
  linarith [diff_nn (write j a (north j)) (a (north j)),
    diff_nn (write j a (east j)) (a (east j))]

theorem perimeter_write (a : Config (Cell m)) (j : Cell m) :
    perimeter (write j a) ≤ perimeter a := by
  let g := fun x => diff (write j a x) (a x)
  have he := sum_le_sum (s := univ) fun x _ => edge_write a j x
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at he
  unfold perimeter
  linarith [north_sum g,east_sum g]

theorem traffic_le (a : Config (Cell m)) : (spins m).model.traffic a ≤ 3 * perimeter a := by
  rw [Model.traffic,perimeter,mul_sum]
  apply sum_le_sum
  intro j _
  split
  · unfold edges
    exact mul_nonneg (by norm_num) (add_nonneg (diff_nn ..) (diff_nn ..))
  · rename_i h
    rw [(active_edges a j h).1]
    have hh : (((spins m).model.visible j).card : ℝ) ≤ 6 := by exact_mod_cast visibility j
    linarith

theorem activity (m : ℕ) [NeZero m] : (spins m).model.Activity perimeter (8*m) 3 where
  scale := by norm_num
  correction := fun j a => perimeter_write a j
  flip := by
    intro i a
    exact (perimeter_move _ _).trans (by linarith [dist_flip a i])
  visible := traffic_le

@[simp] theorem perimeter_ordered (b : Bool) : perimeter (ordered m b) = 0 := by
  simp [perimeter,edges,diff,ordered]

end Gacs.Readout.Square
