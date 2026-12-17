import Kpz.ThermalFlow.MagnonProducts

/-!
# Hopping on a periodic chain

For a general weighted sum of bonds only the two adjacent bonds
contribute to a single flip. Constant weights give the discrete
Laplacian, while linear weights will give the action of a boost.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open scoped Kronecker Fin.CommRing

namespace Kpz.Yangian.Magnon

open Periodic

variable {N d L n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {p F : One d} {κ : ℝ} {h : Two d}


variable {a b : Fin L}

lemma pair_on_vacuum (hp : p*p=p) (hab : a ≠ b) {A B : Two d}
    (he : A * (p ⊗ₖ p) = B * (p ⊗ₖ p)) :
    pair hab A * polarized p L = pair hab B * polarized p L := by
  have hx := congrArg (fun M => pair hab M * polarized p L) he
  simpa only [map_mul,pair_kron,Matrix.mul_assoc,holds hp] using hx

variable [NeZero L] (hL : 4 ≤ L) (H : Hopping h p F κ) (hh : hᴴ = h)
include H

theorem Hopping.link_top (a : Fin L) {z : ℂ} (he : h * (p ⊗ₖ p) = z • (p ⊗ₖ p)) :
    link hL h a * polarized p L = z • polarized p L := by
  have ht : h * (p ⊗ₖ p) = (z • (1 : Two d)) * (p ⊗ₖ p) := by
    rw [Matrix.smul_mul,Matrix.one_mul,he]
  rw [link,pair_on_vacuum H.idem _ ht,map_smul,map_one,Matrix.smul_mul,Matrix.one_mul]

include hh

theorem Hopping.link_stable (a : Fin L) : Commute (link hL h a) (polarized p L) := by
  obtain ⟨z,hz⟩ := H.top
  apply stable H.herm (link_star hL hh _)
  rw [H.link_top hL a hz,Matrix.mul_smul,polarized,tp_mul,H.idem]

theorem Hopping.weighted_stable (w : Fin L → ℂ) :
    Commute (∑ i, w i • link hL h i) (polarized p L) :=
  Commute.sum_left _ _ _ fun i _ => (H.link_stable hL hh i).smul_left _

theorem Hopping.hop_left (a : Fin L) :
    adM (link hL h a) (flipped p F a) =
      (κ:ℂ) • (flipped p F (a+1) - flipped p F a) := by
  have he := H.link_stable hL hh a
  rw [flipped,ad_mul,ad_eq_zero he.eq,Matrix.mul_zero,add_zero]
  have ha := H.left
  rw [← Matrix.smul_mul] at ha
  have ht := pair_on_vacuum H.idem (next_ne hL a).symm ha
  rw [ad_apply,map_sub,map_mul,map_mul,map_smul,map_sub,pair_kron,pair_kron,
    loc_one,loc_one,Matrix.mul_one,Matrix.one_mul,← ad_apply,
    Matrix.smul_mul,Matrix.sub_mul] at ht
  exact ht

theorem Hopping.hop_right (a : Fin L) :
    adM (link hL h a) (flipped p F (a+1)) =
      (κ:ℂ) • (flipped p F a - flipped p F (a+1)) := by
  have he := H.link_stable hL hh a
  rw [flipped,ad_mul,ad_eq_zero he.eq,Matrix.mul_zero,add_zero]
  have ha := H.right
  rw [← Matrix.smul_mul] at ha
  have ht := pair_on_vacuum H.idem (next_ne hL a).symm ha
  rw [ad_apply,map_sub,map_mul,map_mul,map_smul,map_sub,pair_kron,pair_kron,
    loc_one,loc_one,Matrix.mul_one,Matrix.one_mul,← ad_apply,
    Matrix.smul_mul,Matrix.sub_mul] at ht
  exact ht

theorem Hopping.hop (a j : Fin L) :
    adM (link hL h a) (flipped p F j) =
      (if a = j then (κ:ℂ) • (flipped p F (j+1) - flipped p F j) else 0) +
      (if a = j-1 then (κ:ℂ) • (flipped p F (j-1) - flipped p F j) else 0) := by
  by_cases h₁ : a = j
  · subst j
    have h' : a ≠ a-1 := by
      intro e
      exact next_ne hL a ((eq_sub_iff_add_eq.mp e))
    rw [ite_eq_left rfl,ite_eq_right h',add_zero,H.hop_left hL hh]
  have he := H.link_stable hL hh a
  rw [ite_eq_right h₁,zero_add]
  split_ifs with h₂
  · rw [← h₂,show j = a+1 from (eq_sub_iff_add_eq.mp h₂).symm]
    exact H.hop_right hL hh a
  have hs := (loc_pair (next_ne hL a).symm (Ne.symm h₁)
    (show j ≠ a+1 from fun h' => h₂ (eq_sub_iff_add_eq.mpr h'.symm)) F h).symm
  exact ad_eq_zero (hs.mul_right he).eq

theorem Hopping.weighted (w : Fin L → ℂ) (j : Fin L) :
    adM (∑ i, w i • link hL h i) (flipped p F j) =
      (κ:ℂ) • (w j • (flipped p F (j+1) - flipped p F j) +
        w (j-1) • (flipped p F (j-1) - flipped p F j)) := by
  rw [ad_sum_left]
  simp only [ad_smul_left,H.hop hL hh,smul_add,smul_ite,smul_zero,sum_add_distrib,
    sum_ite_eq',mem_univ,ite_true]
  rw [smul_comm (w j),smul_comm (w (j-1))]

theorem Hopping.hamiltonian (j : Fin L) :
    adM (hamiltonian hL h) (flipped p F j) =
      (κ:ℂ) • ((flipped p F (j+1) - flipped p F j) +
        (flipped p F (j-1) - flipped p F j)) := by
  simpa only [one_smul,Periodic.hamiltonian] using H.weighted hL hh (fun _ => 1) j

end Kpz.Yangian.Magnon
