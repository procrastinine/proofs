module

public import Quench.Three.Contour.Cancellation

/-!
# A primitive for a symmetric family of logarithmic pairings

The value at a point uses only the two vectors of logarithms chosen
there. Changes of these choices are explicit. In any analytic local
choice its derivative is the sum of the logarithmic forms over all
oriented edges.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Complex
namespace Quench.Potts.Contour

namespace Bonds

variable {ι : Type*} [Fintype ι] {U : Set ℂ} {f g : ι → ℂ → ℂ} (S : Bonds ι)
  (F : ∀ i, Factors U (f i)) (G : ∀ i, Factors U (g i)) {o z : ℂ}

def action (o z : ℂ) (A B : ι → ℂ) :=
  ∑ i, ∑ j ∈ S.neighbors i, (F i).pair (G j) o z (A i) (B j)

theorem action_change (o : ℂ) {A B A' B' : ι → ℂ} (hz : z ∈ U)
    (ha : ∀ i, exp (A i) = f i z) (hb : ∀ i, exp (B i) = g i z)
    (hb' : ∀ i, exp (B' i) = g i z) :
    S.action F G o z A' B' = S.action F G o z A B + res (S.dot (A'-A) B') := by
  simp only [action,dot_eq,map_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    (F i).pair_change (G j) o z hz (ha i) (hb j) (hb' j)

theorem action_germ (hU : Rectangular U) (hz : z ∈ U)
    (h : S.ZeroRule U f g) (h' : S.ZeroRule U g f)
    {A B : ι → ℂ → ℂ} (ha : ∀ i, BranchAt (f i) (A i) z)
    (hb : ∀ i, BranchAt (g i) (B i) z) :
    ∀ᶠ w in 𝓝 z, S.action F G o w (fun i => A i w) (fun i => B i w) =
      ∑ i, ∑ j ∈ S.neighbors i, (F i).localPair (G j) o z w (A i w) (B j w) := by
  filter_upwards [S.cancel_both F G h h' hz (fun i => (ha i).ne) (fun j => (hb j).ne),
    eventually_all.mpr fun i => (eventually_all_finset (S.neighbors i)).mpr fun j hj =>
      (F i).pair_germ (G j) (o := o) hU hz (h.separate hj) (ha i) (hb j)] with w hw he
  rw [← add_zero (∑ i, ∑ j ∈ S.neighbors i, (F i).localPair (G j) o z w (A i w) (B j w)),
    ← hw]
  simp only [action,map_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j hj => he i j hj

theorem action_deriv (hU : Rectangular U) (ho : o ∈ U) (hz : z ∈ U)
    (h : S.ZeroRule U f g) (h' : S.ZeroRule U g f)
    {A B : ι → ℂ → ℂ} (ha : ∀ i, BranchAt (f i) (A i) z)
    (hb : ∀ i, BranchAt (g i) (B i) z) :
    HasLocalDeriv (fun w => S.action F G o w (fun i => A i w) (fun i => B i w))
      (S.dot (fun i => A i z) (fun i => deriv (B i) z)) z := by
  refine HasLocalDeriv.congr ?_ (S.action_germ F G hU hz h h' ha hb)
  rw [dot_eq]
  exact HasLocalDeriv.sum fun i _ => HasLocalDeriv.sum fun j hj =>
    (F i).pair_deriv (G j) hU ho hz (h.separate hj) (ha i) (hb j)

end Bonds

end Quench.Potts.Contour
end
