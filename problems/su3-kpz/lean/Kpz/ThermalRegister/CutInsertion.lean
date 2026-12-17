import Kpz.ThermalRegister.CutFar

/-!
# Relative insertions at a cut

After expanding the two relative weights the error made by inserting
a new half sweep is a difference of endpoint ratios between two
common factors. This expansion fixes the order of the noncommuting
matrices in the insertion identity.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

variable [NeZero d]

def insertion (η : Bond d) (β : ℝ) (H : Joint α d (edges n+1)) :=
  weight H β * weight (splitFree η α n) (-β)

lemma insertion_first (γ : Type) [Fintype γ] [DecidableEq γ] (η : Bond d) (β : ℝ)
    (H : Joint α d (edges n+1)) :
    eA2 γ (Auxiliary.insertion η β H) = Auxiliary.insertion η β (eA2 γ H) := by
  rw [Auxiliary.insertion,Auxiliary.insertion,map_mul,← weight_hom,← weight_hom,
    eA2_splitFree]

lemma insertion_second (α : Type) [Fintype α] [DecidableEq α] (η : Bond d) (β : ℝ)
    (H : Joint γ d (edges n+1)) :
    eB2 α (Auxiliary.insertion η β H) = Auxiliary.insertion η β (eB2 α H) := by
  rw [Auxiliary.insertion,Auxiliary.insertion,map_mul,← weight_hom,← weight_hom,
    eB2_splitFree]

lemma insertion_split (η : Bond d) (β : ℝ) (b : Bool) (n : ℕ)
    (Y : Joint α d (halfEdges b n+1)) :
    Auxiliary.insertion η β (splitFree η α n + padHalf b n Y) =
      padHalf b n (weight (free η α _ + Y) β * weight (free η α _) (-β)) := by
  have hx := padHalf_other η b n (free η α _)
  have hy := padHalf_other η b n Y
  rw [Auxiliary.insertion,splitFree_eq η b,add_right_comm,weight_joint_split (hx.add_left hy),
    add_comm (padHalf b n _) (padHalf (!b) n _),weight_joint_split hx.symm,Matrix.mul_assoc,
    ← Matrix.mul_assoc (weight (padHalf (!b) n _) _),weight_mul_neg,Matrix.one_mul,map_mul]
  change _ = (padHalf b n).toAlgHom (weight _ β) * (padHalf b n).toAlgHom (weight _ (-β))
  rw [← weight_hom,← weight_hom,map_add]
  rfl

end Auxiliary

namespace Train

variable [NeZero d] {η : Bond d} (T : Train η R) (W : Train η S) (β : ℝ) (b : Bool)

def insertion (n : ℕ) := Auxiliary.insertion η β (T.centre n)

def halfInsertion (n : ℕ) :=
  Auxiliary.insertion η β (splitFree η α n + T.nearTerm b n)

lemma halfInsertion_eq (n : ℕ) :
    T.halfInsertion β b n = padHalf b n
      (weight (free η α _ + T.C (halfEdges b n) (!b)) β * weight (free η α _) (-β)) :=
  insertion_split η β b n _

lemma halfInsertion_half (n : ℕ) : Half b (n+2) (T.halfInsertion β b n) := by
  rw [halfInsertion_eq]
  exact padHalf_half _ _ _

variable [Nonempty α] [Nonempty γ]

lemma FixedEnds.insertion_difference {T : Train η R} (h : T.FixedEnds) (W : Train η S)
    (β : ℝ) (b : Bool) (n : ℕ) :
    let U := eA2 γ (outward R b (n+2) : Joint α d (edges n+1))
    let X := eA2 γ (T.C (edges n) b)
    let F := splitFree η (α × γ) n
    let K := eB2 α (W.centre n)
    turnBy U (Auxiliary.insertion η β (T.paired W b (edges n) (n+2)) -
      insertSide R b (n+2) (W.insertion β n) * eA2 γ (T.halfInsertion β b n)) =
      weight K β * (relative K (K+X) β - relative F (F+X) β) *
        turnBy U (weight F (-β)) := by
  have hu := left_unit (γ:=γ) (outward_unit (n:=edges n+1) R b (n+2))
  dsimp only
  rw [turnBy_sub,turnBy_mul hu,insertSide_apply,turnBy_restore (mul_eq_one_comm.mp hu),
    halfInsertion,insertion,insertion_first,insertion_second,map_add,eA2_splitFree]
  simp only [Auxiliary.insertion,turnBy_mul hu,turnBy_weight hu,h.paired_slide γ,h.unroll,
    Matrix.mul_sub,relative_mul,Matrix.sub_mul]
  rw [relative]
  simp only [Matrix.mul_assoc]

end Train
end Kpz.ThermalTransport
