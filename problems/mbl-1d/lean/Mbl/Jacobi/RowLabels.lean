module

public import Mbl.Jacobi.RowJets

/-!
# Repeated and exceptional derivative labels

A mixed derivative may contain one exceptional matrix direction.
The labelled resolvent equation separates that term from a sum of
identical terms over all repetitions of the diagonal direction.
-/

@[expose] public section
noncomputable section

open Matrix Finset

namespace Mbl.Jacobi.Row

open Probability.Jet

variable {I R α : Type*} [Fintype I] [DecidableEq I] [DecidableEq α]
    [CommRing R] [Algebra ℝ R] {z : R} {A V : Matrix I I ℝ}
    {G W : I → Row I R} {x y : I} {a : α} {S T : Finset α} {C : α → Matrix I I ℝ}

local notation "ι" => algebraMap ℝ R

def labelled (G W : I → Row I R) (x y : I) (a : α) (S : Finset α) : Row I R :=
  if a ∈ S then varyRow G W x y (S.erase a).card else repeatRow G x y S.card

private lemma ordinary (h : Variation z A V G W) (ha : a ∉ S)
    (hc : ∀ i ∈ S, i ≠ a → C i = Matrix.single x x 1) (v : I → ℝ) :
    z * labelled G W x y a S v - labelled G W x y a S (A *ᵥ v) =
      (if S = ∅ then ι (v y) else 0) +
        ∑ i ∈ S, labelled G W x y a (S.erase i) (C i *ᵥ v) := by
  have hh (i : α) (hi : i ∈ S) :
      labelled G W x y a (S.erase i) (C i *ᵥ v) =
        repeatRow G x y (S.card-1) (Matrix.single x x 1 *ᵥ v) := by
    have hn : i ≠ a := by rintro rfl; exact ha hi
    rw [hc i hi hn, labelled, ite_eq_right (fun h => ha (mem_erase.mp h).2),
      card_erase_of_mem hi]
  rw [sum_congr rfl hh, sum_const, nsmul_eq_mul, labelled, ite_eq_right ha,
    h.repeated x y S.card v]
  simp only [map_natCast, card_eq_zero]

private lemma exceptional (h : Variation z A V G W) (ha : a ∈ S) (hv : C a = V)
    (hc : ∀ i ∈ S, i ≠ a → C i = Matrix.single x x 1) (v : I → ℝ) :
    z * labelled G W x y a S v - labelled G W x y a S (A *ᵥ v) =
      (if S = ∅ then ι (v y) else 0) +
        ∑ i ∈ S, labelled G W x y a (S.erase i) (C i *ᵥ v) := by
  have hh (i : α) (hi : i ∈ S.erase a) :
      labelled G W x y a (S.erase i) (C i *ᵥ v) =
        varyRow G W x y ((S.erase a).card-1) (Matrix.single x x 1 *ᵥ v) := by
    obtain ⟨hn, hi'⟩ := mem_erase.mp hi
    rw [hc i hi' hn, labelled, ite_eq_left (mem_erase.mpr ⟨hn.symm,ha⟩),
      erase_right_comm, card_erase_of_mem hi]
  rw [← add_sum_erase _ _ ha, sum_congr rfl hh, sum_const, nsmul_eq_mul,
    ite_eq_right (nonempty_iff_ne_empty.mp ⟨a,ha⟩), zero_add, hv,
    labelled, ite_eq_left ha, labelled, ite_eq_right (notMem_erase _ _),
    h.vary x y (S.erase a).card v, map_natCast]

/-- The displayed repeated and varied rows solve the differentiated
resolvent equation on all subsets of T. -/
theorem Variation.labelled (h : Variation z A V G W) (hv : a ∈ T → C a = V)
    (hc : ∀ i ∈ T, i ≠ a → C i = Matrix.single x x 1) (y : I) :
    InverseRow z (affine A C) y T (Row.labelled G W x y a) := by
  intro S hS v
  rw [Probability.Jet.flip, pair_affine _ _ (fun M U => Row.labelled G W x y a U (M *ᵥ v))
    (fun U => by rw [zero_mulVec, map_zero]), ← sub_sub]
  apply sub_eq_iff_eq_add.mpr
  by_cases ha : a ∈ S
  · exact exceptional h ha (hv (hS ha)) (fun i hi => hc i (hS hi)) v
  · exact ordinary h ha (fun i hi => hc i (hS hi)) v

end Mbl.Jacobi.Row
