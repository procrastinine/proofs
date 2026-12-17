import Kpz.ThermalRegister.CutHalfEnergy
import Kpz.ThermalRegister.CutCovariance

/-!
# Sliding a new endpoint through a half interval

Both the cut Hamiltonian and the split Hamiltonian with its new
endpoint turn into the old operator plus the same distant endpoint.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Train

variable [NeZero d] {η : Bond d} (T : Train η R) (W : Train η S)

def nearTerm (b : Bool) (n : ℕ) : Joint α d (edges n+1) :=
  padHalf b n (T.C (halfEdges b n) (!b))

lemma nearTerm_half (b : Bool) (n : ℕ) : Half b (n+2) (T.nearTerm b n) :=
  padHalf_half _ _ _

lemma FixedEnds.padded {T : Train η R} (h : T.FixedEnds) (b : Bool) (n : ℕ) :
    padHalf b n (T.C (halfEdges b n) b) = T.C (edges n) b := by
  obtain ⟨X,hX⟩ := h
  rw [hX,hX,padHalf_end]

lemma slide_between (b : Bool) (n : ℕ) :
    turnBy (if b then R.Ug else R.Ugᴴ) (free η α n + T.C n (!b)) =
      free η α n + T.C n b := by
  have h := turnBy_move R.Ug_unitary.2 (T.slide n)
  cases b
  · change turnBy R.Ugᴴ (free η α n + T.C n true) = _
    rw [← h,turnBy_remove R.Ug_unitary.1]
  · exact h

variable [Nonempty α] [Nonempty γ]

lemma slide_padded (b : Bool) (n : ℕ) :
    turnBy (outward R b (n+2)) (splitFree η α n + T.nearTerm b n) =
      splitFree η α n + padHalf b n (T.C (halfEdges b n) b) := by
  have he := congrArg (padHalf b n) (T.slide_between b (halfEdges b n))
  simp only [turnBy,map_mul,map_add,show ∀ X : Joint α d (halfEdges b n+1),
    padHalf b n Xᴴ = (padHalf b n X)ᴴ from fun X => map_star _ X,
    padHalf_outward] at he
  have hc : Commute (outward R b (n+2)) (padHalf (!b) n (free η α _)) := by
    rw [← padHalf_outward]
    exact padHalf_other _ _ _ _
  rw [splitFree_eq η b,add_right_comm,turnBy_add,turnBy_move (mul_eq_one_comm.mp
    (outward_unit _ _ _)) hc,add_right_comm _ _ (padHalf b n (T.C _ _))]
  exact congrArg (· + _) he

lemma FixedEnds.split_slide {T : Train η R} (h : T.FixedEnds) (b : Bool) (n : ℕ) :
    turnBy (outward R b (n+2)) (splitFree η α n + T.nearTerm b n) =
      splitFree η α n + T.C (edges n) b := by
  rw [slide_padded,h.padded]

lemma FixedEnds.unroll {T : Train η R} (h : T.FixedEnds) (W : Train η S) (b : Bool) (n : ℕ) :
    turnBy (eA2 γ (outward R b (n+2))) (T.paired W b (edges n) (n+2)) =
      eB2 α (W.centre n) + eA2 γ (T.C (edges n) b) := by
  have hk : n+2 ≤ edges n + 1 := by unfold edges; omega
  have hc := outward_other S hk (b:=b)
    (show Half b (n+2) (T.C (edges n) b) by rw [← h.padded]; exact padHalf_half _ _ _)
  have hu := right_unit (α:=α) (outward_unit (n:=edges n+1) S (!b) (n+2))
  rw [← turnBy_remove hu (eB2 α (W.centre n) + _),← turnBy_remove hu (turnBy _ _)]
  rw [T.paired_separate W b hk,turnBy_add,turnBy_move (mul_eq_one_comm.mp hu) hc,centre,
      other_separate _ _ hk,ends,add_right_comm]


lemma FixedEnds.paired_slide {T : Train η R} (h : T.FixedEnds) (γ : Type)
    [Fintype γ] [DecidableEq γ] (b : Bool) (n : ℕ) :
    turnBy (eA2 γ (outward R b (n+2))) (splitFree η (α × γ) n + eA2 γ (T.nearTerm b n)) =
      splitFree η (α × γ) n + eA2 γ (T.C (edges n) b) := by
  rw [← eA2_splitFree γ,← map_add,turnBy_left,h.split_slide,map_add,eA2_splitFree]

lemma FixedEnds.defect {T : Train η R} (h : T.FixedEnds) (W : Train η S) (b : Bool) (n : ℕ) :
    T.paired W b (edges n) (n+2) - splitFree η (α × γ) n =
      insertSide R b (n+2) (W.centre n - splitFree η γ n) + eA2 γ (T.nearTerm b n) := by
  have hu := left_unit (γ:=γ) (outward_unit (n:=edges n+1) R b (n+2))
  have he := congrArg (turnBy (eA2 γ (outward R b (n+2)))ᴴ)
    (congrArg₂ (· - ·) (h.unroll W b n) (h.paired_slide γ b n))
  have hd (U X Y : Joint (α × γ) d (edges n+1)) :
      turnBy U (X-Y) = turnBy U X - turnBy U Y := by
    rw [turnBy,turnBy,turnBy,Matrix.mul_sub,Matrix.sub_mul]
  rw [hd,turnBy_remove hu,turnBy_remove hu,add_sub_add_right_eq_sub] at he
  rw [insertSide_apply,map_sub,eB2_splitFree,← he]
  abel

end Train
end Kpz.ThermalTransport
