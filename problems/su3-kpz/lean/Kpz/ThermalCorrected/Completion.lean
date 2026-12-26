import Kpz.ThermalCorrected.SpinWindow
import Kpz.YangianCorrected.CompletedEnds

/-!
# Complete terms at the ends of an interval

If an interaction contains a term on a single site, the sum over the bonds of an interval contains only a part of this term at the first and at the last site. A completion consists of
the two missing parts. They conserve the spin of a site.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

open Kpz.ThermalCurrent Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Window Weighted
open Kpz.Yangian.Corrected.Cartesian

variable {d n l j : ℕ} {S : Cartesian (One d)} {ω : Type} {F : Family ω (Obs d (n+1))} {A : Finset ω}

/-- Two operators on a site that are added to the energy of an interval at its first and at its last site. -/
structure Completion (S : Cartesian (One d)) where
  first : One d
  last : One d
  first_herm : firstᴴ = first
  last_herm : lastᴴ = last
  first_spin : ∀ i, Commute first (S i)
  last_spin : ∀ i, Commute last (S i)

/-- An operator at a given site of a chain. -/
def siteOp (n x : ℕ) (q : One d) : Obs d (n+1) := if hx : x < n+1 then loc ⟨x,hx⟩ q else 0

lemma siteOp_star (n x : ℕ) {q : One d} (hq : qᴴ = q) : (siteOp n x q)ᴴ = siteOp n x q := by
  unfold siteOp
  split
  · rw [conjTranspose_loc,hq]
  · exact conjTranspose_zero

lemma siteOp_norm [NeZero d] (n x : ℕ) (q : One d) : ‖siteOp n x q‖ ≤ ‖q‖ := by
  unfold siteOp
  split
  · exact Kpz.Experiment.norm_loc_op_le _ _
  · rw [norm_zero]
    exact norm_nonneg _

lemma siteOp_outside {x : ℕ} (q : One d) {y : Fin (n+1)} (hy : y.val ≠ x) : (siteMU y).Comm (siteOp n x q) := by
  unfold siteOp
  split
  · intro a b
    rw [siteMU_E]
    exact loc_comm (fun h => hy (congrArg Fin.val h).symm) _ _
  · exact fun a b => by simp

/-- An operator on a site that commutes with the spins of the site commutes with the spin of an interval. -/
lemma RealSpins.siteOp_spin (h : RealSpins S F A) {q : One d} (hq : ∀ i, Commute q (S i)) (x l j : ℕ) (a : Fin 3) : Commute (siteOp n x q) (Q F.S l j a) := by
  rw [Q,Finset.sum_apply]
  refine Commute.sum_right _ _ _ fun y _ => ?_
  rw [h.site,siteOp]
  split
  · split
    · rename_i hx hy
      by_cases hxy : x = y
      · subst hxy
        change loc _ _*loc _ _ = loc _ _*loc _ _
        rw [loc_mul_loc,loc_mul_loc,(hq a).eq]
      · exact loc_comm (fun h => hxy (congrArg Fin.val h)) _ _
    · exact Commute.zero_right _
  · exact Commute.zero_left _

namespace Completion

instance : Inhabited (Completion S) := ⟨⟨0,0,conjTranspose_zero,conjTranspose_zero,fun _ => Commute.zero_left _,fun _ => Commute.zero_left _⟩⟩

variable (f : Completion S)

/-- The size of the two missing terms. -/
def size : ℝ := ‖f.first‖+‖f.last‖

lemma size_nonneg : 0 ≤ f.size := add_nonneg (norm_nonneg _) (norm_nonneg _)

/-- A bound for the two end terms of a row. -/
def bound : ℝ := 1+2*f.size

lemma one_le_bound : 1 ≤ f.bound := le_add_of_nonneg_right (mul_nonneg zero_le_two f.size_nonneg)

lemma bound_pos : 0 < f.bound := one_pos.trans_le f.one_le_bound

/-- The missing terms of the interval from `l` to `j` in a chain. -/
def ends (n l j : ℕ) : Obs d (n+1) := siteOp n l f.first+siteOp n (j-1) f.last

lemma ends_star (n l j : ℕ) : (f.ends n l j)ᴴ = f.ends n l j := by
  rw [ends,conjTranspose_add,siteOp_star _ _ f.first_herm,siteOp_star _ _ f.last_herm]

lemma ends_norm [NeZero d] (n l j : ℕ) : ‖f.ends n l j‖ ≤ f.size := (norm_add_le _ _).trans (add_le_add (siteOp_norm _ _ _) (siteOp_norm _ _ _))

lemma ends_spin (h : RealSpins S F A) (l j x y : ℕ) (a : Fin 3) : Commute (f.ends n l j) (Q F.S x y a) :=
  (h.siteOp_spin f.first_spin _ _ _ _).add_left (h.siteOp_spin f.last_spin _ _ _ _)

end Completion

end Kpz.ThermalTransport.FiniteRow
