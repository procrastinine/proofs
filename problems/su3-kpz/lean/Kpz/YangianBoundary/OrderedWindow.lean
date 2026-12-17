import Kpz.YangianBoundary.OrderedOverlap

/-!
# Microscopic windows of the ordered spin

A cut between cells also partitions the physical lattice into two
half-lines. An interval with its last left spin at the cut may stop
inside a cell at either end. We work with the actual physical spins
on that interval.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker


namespace Kpz.Yangian

open Kpz.Setting Cells Periodic

variable {N d L m n : ℕ} {G : LieAlg N} (V : Rep G (Fin d)) (q : One d)

/-- Ordered spin on a prescribed set of microscopic sites. -/
def orderedOn (S : Finset (Fin L)) : Obs d L :=
  -Complex.I • ∑ a, ∑ j : Fin L, ∑ i ∈ (Iio j).filter (fun i => i ∈ S ∧ j ∈ S),
    loc i (adM (V.T a) q) * loc j (V.T a)

theorem ordered_missing (S : Finset (Fin L)) :
    ordered V q L - orderedOn V q S =
    -Complex.I • ∑ a, ∑ j : Fin L, ∑ i ∈ (Iio j).filter (fun i => ¬ (i ∈ S ∧ j ∈ S)),
      loc i (adM (V.T a) q) * loc j (V.T a) := by
  simp only [ordered,orderedOn,Finset.sum_mul,← smul_sub,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun j _ => ?_
  exact sub_eq_iff_eq_add'.mpr (sum_filter_add_sum_filter_not _ _ _).symm

/-- Sites from the microscopic interval beginning at position o
and containing k consecutive spins. -/
def siteWindow (L o k : ℕ) : Finset (Fin L) :=
  univ.filter fun i => o ≤ i.val ∧ i.val < o+k

theorem ordered_interval [NeZero d] {o k : ℕ} (h : o+k ≤ L) :
    padL d 0 L o k (ordered V q k) = orderedOn V q (siteWindow L o k) := by
  rw [ordered,orderedOn,map_smul,map_sum]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  simp only [Finset.sum_mul,map_sum,padL_mul h]
  have he (j : Fin L) :
      ∑ i ∈ (Iio j).filter (fun i => i ∈ siteWindow L o k ∧ j ∈ siteWindow L o k),
        loc i (adM (V.T a) q) * loc j (V.T a) =
      if j ∈ siteWindow L o k then
        ∑ i ∈ (Iio j).filter (fun i => i ∈ siteWindow L o k),
          loc i (adM (V.T a) q) * loc j (V.T a)
      else 0 := by
    by_cases hj : j ∈ siteWindow L o k <;> simp [hj]
  simp_rw [he]
  rw [← sum_filter]
  refine sum_bij (fun j _ => ⟨o+j.val,by omega⟩) ?_ ?_ ?_ ?_
  · intro j _
    simp only [mem_filter,mem_univ,true_and,siteWindow]
    omega
  · intro j _ j' _ e
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  · intro j hj
    simp only [mem_filter,mem_univ,true_and,siteWindow] at hj
    exact ⟨⟨j.val-o,by omega⟩,mem_univ _,Fin.ext (by dsimp; omega)⟩
  intro j _
  refine sum_bij (fun i _ => ⟨o+i.val,by omega⟩) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_Iio,Fin.lt_def] at hi
    simp only [mem_filter,mem_univ,true_and,siteWindow,mem_Iio,Fin.lt_def]
    omega
  · intro i _ i' _ e
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  · intro i hi
    simp only [mem_filter,mem_univ,true_and,siteWindow,mem_Iio,Fin.lt_def] at hi
    exact ⟨⟨i.val-o,by omega⟩,mem_Iio.mpr (Fin.lt_def.mpr (by dsimp; omega)),
      Fin.ext (by dsimp; omega)⟩
  intro i _
  rw [padL_loc h 0 i ⟨o+i.val,by omega⟩ rfl,padL_loc h 0 j ⟨o+j.val,by omega⟩ rfl]

namespace Cells

def CoversMiddle (m n : ℕ) (S : Finset (Fin (m*(edges n+1)))) :=
  ∀ i : Fin (edges n+1), 2 ≤ i.val → i.val < edges n →
    ∀ a : Fin m, index m (edges n+1) (i,a) ∈ S

lemma missing_wide {S : Finset (Fin (m*(edges n+1)))} (hs : CoversMiddle m n S)
    {i j : Fin (edges n+1)} {a b : Fin m}
    (h : ¬ (index m (edges n+1) (i,a) ∈ S ∧ index m (edges n+1) (j,b) ∈ S)) :
    wide n (n/64) i j := by
  by_contra hh
  simp only [wide,middle,edges] at hh
  exact h ⟨hs i (by omega) (by unfold edges; omega) a,
    hs j (by omega) (by unfold edges; omega) b⟩

def cutOrigin (m R : ℕ) := m*(R/m+2)-(R+1)

variable [NeZero m]

lemma cut_fits (R : ℕ) : cutOrigin m R + (2*R+1) ≤ m*(edges (R/m)+1) := by
  have h₁ := Nat.mul_div_le R m
  have h₂ := Nat.mod_lt R (NeZero.pos m)
  have h₃ := Nat.mod_add_div R m
  unfold cutOrigin edges
  rw [Nat.mul_add m _ 2,Nat.mul_succ m (2*(R/m+1)),Nat.mul_left_comm m 2,Nat.mul_succ m (R/m)]
  omega

lemma cut_aligned (R : ℕ) : cutOrigin m R + (R+1) = m*(cut (R/m)).val := by
  have h₂ := Nat.mod_lt R (NeZero.pos m)
  have h₃ := Nat.mod_add_div R m
  simp only [cutOrigin,cut,Fin.val_succ,middle]
  rw [Nat.sub_add_cancel]
  rw [Nat.mul_add m _ 2]
  omega

lemma middle_covered (R : ℕ) :
    CoversMiddle m (R/m)
      (siteWindow (m*(edges (R/m)+1)) (cutOrigin m R) (2*R+1)) := by
  intro i hi hi' a
  simp only [siteWindow,mem_filter,mem_univ,true_and,index_val]
  have h₁ := Nat.mul_div_le R m
  have h₂ := Nat.mod_lt R (NeZero.pos m)
  have h₃ := Nat.mod_add_div R m
  have hu := Nat.mul_le_mul_left m hi'
  have hl := Nat.mul_le_mul_left m hi
  unfold edges at hu
  rw [Nat.mul_succ m i.val,Nat.mul_left_comm m 2,Nat.mul_succ m (R/m)] at hu
  unfold cutOrigin
  rw [Nat.mul_add m _ 2]
  omega

end Cells
end Kpz.Yangian
