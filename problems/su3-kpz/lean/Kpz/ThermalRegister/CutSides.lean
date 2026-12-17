import Kpz.ThermalRegister.CutPartial

/-!
# The two directions of a cut inclusion

The new register is written first in tensor order in both cases.
The Boolean records whether the sweep uses the right or left half.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

def insertSide (R : Gate α d) (b : Bool) (k : ℕ) :
    Joint γ d n →⋆ₐ[ℂ] Joint (α × γ) d n :=
  (turnHom (eA2 γ (outward R b k))ᴴ (by rw [conjTranspose_conjTranspose]
                                        exact mul_eq_one_comm.mp
                                          (left_unit (outward_unit R b k)))).comp
    { eB2 α with map_star' := fun X => eB2_conjTranspose X }

lemma insertSide_apply (R : Gate α d) (b : Bool) (k : ℕ) (A : Joint γ d n) :
    insertSide R b k A = turnBy (eA2 γ (outward R b k))ᴴ (eB2 α A) := rfl

lemma insertSide_right (R : Gate α d) (k : ℕ) (A : Joint γ d n) :
    insertSide R true k A = includeRight R k A := rfl

lemma insertSide_left (R : Gate α d) (k : ℕ) (A : Joint γ d n) :
    insertSide R false k A =
      relabel (Equiv.prodComm γ α) (includeLeft R k A) := by
  rw [insertSide_apply,includeLeft_apply,relabel_turn,swap_left,swap_right,
    outward,ite_eq_right (by decide),eA2_conjTranspose,conjTranspose_conjTranspose]

variable [NeZero d]

lemma Half.insert {b : Bool} {A : Joint γ d (n+1)} (h : Half b k A) (R : Gate α d) :
    Half b k (insertSide R b k A) :=
  (h.second α).turn ((outward_half R b k).first γ).star

end Auxiliary

namespace Train

variable [NeZero d] [Nonempty α] [Nonempty γ] {η : Bond d}
    (T : Train η R) (W : Train η S)

def paired (b : Bool) (n k : ℕ) : Joint (α × γ) d (n+1) :=
  if b then (T.combine W).cut n k else (T.append W).cut n k

def ends (b : Bool) (n : ℕ) : Joint (α × γ) d (n+1) :=
  free η (α × γ) n + eA2 γ (T.C n b) + eB2 α (W.C n (!b))

omit [Nonempty α] [Nonempty γ] in
lemma ends_herm (b : Bool) (n : ℕ) : (T.ends W b n)ᴴ = T.ends W b n := by
  rw [ends,conjTranspose_add,conjTranspose_add,free_herm,← eA2_conjTranspose,
    ← eB2_conjTranspose,(T.local_term _ _).herm,(W.local_term _ _).herm]

lemma paired_herm (b : Bool) (n k : ℕ) : (T.paired W b n k)ᴴ = T.paired W b n k := by
  unfold paired
  split <;> exact cut_herm _ _ _

lemma to_boundary (b : Bool) (hk : k ≤ n+1) :
    turnBy (outward R b k) (T.cut n k) = free η α n + T.C n b := by
  cases b
  · exact T.cut_incoming _ _
  · exact T.cut_outgoing hk

lemma paired_separate (b : Bool) (hk : k ≤ n+1) :
    turnBy (eB2 α (outward S (!b) k))
      (turnBy (eA2 γ (outward R b k)) (T.paired W b n k)) = T.ends W b n := by
  cases b with
  | true =>
    rw [turnBy_comm (outward_other S hk (outward_half R true k))]
    change turnBy (eA2 γ (tailRow R k)) (turnBy (eB2 α (S.Uk k)ᴴ)
      ((T.combine W).cut n k)) = T.opposite W n
    rw [eB2_conjTranspose,T.cut_opposite W hk]
  | false =>
    change turnBy (eB2 α (tailRow S k))
        (turnBy (eA2 γ (R.Uk k)ᴴ) ((T.append W).cut n k)) = _
    have he := congrArg (relabel (Equiv.prodComm γ α)) (W.cut_opposite T hk)
    rw [relabel_turn,relabel_turn,relabel_star,swap_left,swap_right,opposite,
      map_add,map_add,swap_left,swap_right,free,relabel_site,add_right_comm] at he
    rw [T.append_cut,eA2_conjTranspose]
    exact he

omit [Nonempty α] in
lemma other_separate (b : Bool) (hk : k ≤ n+1) :
    turnBy (eB2 α (outward S (!b) k)) (eB2 α (W.cut n k)) =
      free η (α × γ) n + eB2 α (W.C n (!b)) := by
  rw [turnBy_right,W.to_boundary _ hk,map_add,free,free,eB2_site]

lemma paired_gibbs (b : Bool) (hk : k ≤ n+1) (β : ℝ)
    (A : Joint γ d (n+1)) (B : Joint (α × γ) d (n+1)) :
    gibbs (T.paired W b n k) β (B * insertSide R b k A) =
      gibbs (T.ends W b n) β
        (turnBy (eB2 α (outward S (!b) k)) (turnBy (eA2 γ (outward R b k)) B * eB2 α A)) := by
  have hu := left_unit (γ:=γ) (outward_unit (n:=n+1) R b k)
  have hv := right_unit (α:=α) (outward_unit (n:=n+1) S (!b) k)
  rw [turnBy_gibbs hu,turnBy_gibbs hv,T.paired_separate W b hk,turnBy_mul hu,insertSide_apply,
    turnBy_restore (mul_eq_one_comm.mp hu)]

end Train
end Kpz.ThermalTransport
