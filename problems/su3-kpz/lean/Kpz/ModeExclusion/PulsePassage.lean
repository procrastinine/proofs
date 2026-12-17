import Kpz.ModeExclusion.PulseSigns

/-!
# Scalar comparison for every signed rectangular label

The two rectangles need not have the same height. The sole width
restriction is that the moving row be at most half the width of the
observed one.
-/
noncomputable section

open Matrix Finset Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Braid
open Kpz.LaxFamily Kpz.Lax Kpz.Profile.Cut.Contact
open scoped Kronecker

namespace Kpz.ModeExclusion.Quantum

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {n d a b s t : ℕ} [NeZero d]
  {S : Kpz.LaxFamily.Setting n d} {R : RectangleModule ι d a s}
  {W : RectangleModule κ d b t} {D : Mat (ι × κ)} {v : ℝ}

open RectangleModule Kpz.Setting Kpz.Fibre Kpz.Profile.Cut
open scoped InnerProductSpace

open Kpz.Profile.Optical
variable {E : Mat (ι × κ)}
  (h : Tangent (frontAxis κ R) (backAxis ι W) v (joint d E) (joint d D))
  (ht : tauA D = 0)
  (hS : IsDefiningSU S) (ha : a < d) (ha₁ : 1 ≤ a) (hb : b < d) (hb₁ : 1 ≤ b)
  (hs : 1 ≤ s) (hu : 1 ≤ t) (hw : 2*halfWidth b t ≤ halfWidth a s)


include hS ha ha₁ hb hb₁ hs hu hw in
lemma single_output (v : ℝ) {k : ℕ} (hk : 1 ≤ k) (m L : ℕ) :
    let H := W.realGate S hS hb.le hb₁ v
    let Y := observe d (ramp hS R ha₁ ha k m L)
    discrepancy (regular_rectangle S W hS hb.le hb₁ hu v)
      (fun i => H.Trow (spinCut hS R ha.le ha₁ 0 i)) (spinCut hS W hb.le hb₁ v)
      k m L (halfWidth a s) Y ≤ thinCost S (halfWidth a s) (halfWidth b t) v k m := by
  obtain ⟨E,D,h₀,h₁⟩ := rectangular_tangent R W ha.le hb.le v
  exact h₁.passage h₀ hS ha ha₁ hb hb₁ hs hu hw E.property.1 hk m L

include hS ha ha₁ hb hb₁ hs hu hw in
lemma single_forward (v : ℝ) {k : ℕ} (hk : 1 ≤ k) (m L : ℕ) :
    let B := spinCut hS W hb.le hb₁ v
    let r := halfWidth a s
    discrepancy (regular_rectangle S W hS hb.le hb₁ hu v)
      (spinCut hS R ha.le ha₁ 0) B k m L r (observe d (ramp hS R ha₁ ha k m L)) ≤
        thinCost S r (halfWidth b t) v k m + price k r B := by
  refine (discrepancy_positive (spin_rectangle hS R ha ha₁ hs 0)
    (spin_rectangle hS W hb hb₁ hu v) (realGate_commute R W hS ha.le hb.le ha₁ hb₁ 0 v)
    k m L _ _).trans ?_
  exact add_le_add_left (single_output (R:=R) (W:=W) hS ha ha₁ hb hb₁ hs hu hw v hk m L) _

include hS ha ha₁ hb hb₁ hs hu hw in
lemma single_reverse (v : ℝ) {k : ℕ} (hk : 1 ≤ k) (m L : ℕ) :
    let H := W.realGate S hS hb.le hb₁ v
    let B := spinCut hS W hb.le hb₁ v
    discrepancy (regular_rectangle S W hS hb.le hb₁ hu v).flip
      (spinCut hS R ha.le ha₁ 0) (fun i => -(star H.Trow (B i))) k m L
      (halfWidth a s) (observe d (ramp hS R ha₁ ha k m L)) ≤
        thinCost S (halfWidth a s) (halfWidth b t) v k m := by
  intro H B
  refine (discrepancy_negative (spin_rectangle hS W hb hb₁ hu v)
    (spinCut hS R ha.le ha₁ 0) _ _ _ _ _).trans_le ?_
  exact single_output (R:=R) (W:=W) hS ha ha₁ hb hb₁ hs hu hw v hk m L

def rowWidth (i : RowIndex d) := halfWidth (i.1.val+1) (i.2+1)

include hS ha ha₁ hs in
theorem signed_passage (R : RectangleModule ι d a s)
    (i : RowIndex d × Bool) (hi : 2*rowWidth i.1 ≤ halfWidth a s)
    (v : ℝ) {k : ℕ} (hk : 1 ≤ k) (m L : ℕ) :
    let r := halfWidth a s
    let B := orientedCut hS i v
    discrepancy (oriented_spin hS i v).regular (spinCut hS R ha.le ha₁ 0) B
      k m L r (observe d (ramp hS R ha₁ ha k m L)) ≤
        thinCost S r (rowWidth i.1) v k m + price k r B := by
  let W := exteriorRectangle (row_height i.1) (i.1.2+1)
  have he := row_height_lt i.1
  rcases i with ⟨i,_|_⟩
  · refine le_trans (single_reverse (R:=R) (W:=W)
      hS ha ha₁ he (Nat.succ_pos _) hs (Nat.succ_pos _) hi v hk m L) ?_
    exact le_add_of_nonneg_right (sq_nonneg _)
  · exact single_forward (R:=R) (W:=W) hS ha ha₁ he (Nat.succ_pos _)
      hs (Nat.succ_pos _) hi v hk m L

end Kpz.ModeExclusion.Quantum
