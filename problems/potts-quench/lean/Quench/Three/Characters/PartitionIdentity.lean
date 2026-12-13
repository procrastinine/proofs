module

public import Quench.Three.Characters.Slices

/-!
# The three-state partition function from the ring

The difference between the microscopic generating function and the
balanced theta kernel has zero iterated vacuum coefficient. Projection
in either variable selects the same phase of that kernel. The resulting
one-dimensional comparison forces the full difference to vanish.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Modular

open Complex FourPhase
open scoped Real

variable {z t : ℂ}

def difference (z t : ℂ) := series z t - candidate z t

def piece (i : Index) (z t : ℂ) := group i z t - weight i * f i z * f i t

theorem piece_sum (hz : 0 < z.im) (ht : 0 < t.im) :
    difference z t = ∑ i, piece i z t := by
  simp only [difference,series_group hz ht,candidate,piece,sum_sub_distrib]

theorem piece_T (i : Index) (hz : 0 < z.im) (ht : 0 < t.im) :
    piece i (z+1) t = phases.z i * piece i z t ∧
      piece i z (t+1) = phases.z i * piece i z t := by
  rw [piece,piece,piece,(group_T i z t).1,(group_T i z t).2,f_T i z hz,f_T i t ht]
  constructor <;> ring

theorem difference_T (hz : 0 < z.im) (ht : 0 < t.im) :
    difference (z+1) t = difference z (t+1) := by
  rw [piece_sum (by simpa using hz : 0 < (z+1).im) ht,
    piece_sum hz (by simpa using ht : 0 < (t+1).im)]
  exact sum_congr rfl fun i _ => (piece_T i hz ht).1.trans (piece_T i hz ht).2.symm

theorem difference_S (hz : 0 < z.im) (ht : 0 < t.im) :
    difference (-(1/z)) t = difference z (-(1/t)) := by
  rw [difference,difference,series_swap_S hz ht,candidate_swap_S hz ht]

theorem slices_left : Slices difference piece (fun t => leftHead t - f 0 t) := by
  constructor
  · exact fun _ _ hz ht => (series_diff hz ht).1.sub (candidate_diff hz ht).1
  · exact fun t ht => (series_lead_left ht).sub (candidate_lead t)
  · exact fun t ht => ⟨fun _ hz => piece_sum hz ht,fun i _ hz => (piece_T i hz ht).1⟩
  · exact fun _ _ => difference_T
  exact fun _ _ => difference_S

theorem slices_right : Slices (fun t z => difference z t) (fun i t z => piece i z t)
    (fun z => rightHead z - f 0 z) := by
  constructor
  · exact fun _ _ ht hz => (series_diff hz ht).2.sub (candidate_diff hz ht).2
  · exact fun z hz => (series_lead_right hz).sub
      ((candidate_lead z).congr (.of_forall fun t => candidate_symm t z))
  · exact fun z hz => ⟨fun _ ht => piece_sum hz ht,fun i _ ht => (piece_T i hz ht).2⟩
  · exact fun _ _ ht hz => (difference_T hz ht).symm
  exact fun _ _ ht hz => (difference_S hz ht).symm

/-- The coefficient on the left is the stabilized number of microscopic
eigenlines in each fixed energy and momentum window. -/
theorem partition_identity (hz : 0 < z.im) (ht : 0 < t.im) :
    (∑' a : Label, (count a:ℂ) * turn a.chiralL z * turn a.chiralR t) =
      ∑ i, weight i * f i z * f i t := by
  apply sub_eq_zero.mp
  refine slices_left.unique slices_right ?_ hz ht
  simpa only [ite_true,sub_self] using lead_leftHead.sub (character_lead 0)

/-- Equality holds after restricting to any one family, before setting the
two arguments equal up to reflection. -/
theorem family_identity (i : Index) (hz : 0 < z.im) (ht : 0 < t.im) :
    group i z t = weight i * f i z * f i t := by
  let F : slices_left.space.V := ⟨slice difference t,slice_mem difference ht⟩
  have hF : F = 0 := by
    apply slices_left.space.ext
    intro u hu
    change slice difference t u = 0
    rw [slice_eq difference t hu,difference]
    exact sub_eq_zero.mpr (partition_identity hu ht)
  have h := slices_left.space.projected (F := F) (slices_left.sliced_split ht) i hz
  rw [hF,map_zero] at h
  exact sub_eq_zero.mp h.symm

end Quench.Potts.Three.Modular
end
