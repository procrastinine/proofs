import Kpz.ThermalCurrent.VertexShiftRotate
import Kpz.ThermalRegister.CutSides

/-!
# A one-step translation preserves finite support at a cut
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
open Filter Topology

namespace Kpz.ThermalTransport

variable {d n k l s r t : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d} [NeZero d] {η : Bond d} {β : ℝ}

namespace Auxiliary


lemma advance_last (n : ℕ) : Fin.last (edges n) + 1 = 0 := by
  apply Fin.ext
  have h : 1 < edges n+1 := by unfold edges; omega
  rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt h,Fin.val_last,Nat.mod_self,Fin.val_zero]

variable {X : Joint α d (edges n+1)}

lemma Middle.advance (h : Middle n r X) (hr : r ≤ n) :
    Middle n (r+1) (advanceJoint α d _ X) := by
  intro b j hj
  by_cases hz : j.val = 0
  · have hh := advance_away (h true (Fin.last (edges n))
      (show n+1+r+1 ≤ edges n from by unfold edges; omega))
    rw [advance_last,show (0:Fin (edges n+1)) = j from Fin.ext hz.symm] at hh
    exact hh
  let i : Fin (edges n+1) := ⟨j.val-1,by omega⟩
  have hi : i.val+1 = j.val := Nat.sub_add_cancel (by omega)
  have hh : (SU α i).Comm X := by
    apply h b
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hj ⊢ <;> omega
  rw [←advance_at hi]
  exact advance_away hh

lemma Middle.retreat (h : Middle n r X) (hr : r ≤ n) :
    Middle n (r+1) ((advanceJoint α d _).symm X) := by
  intro b i hi
  apply advance_away_inv
  by_cases hz : i.val = edges n
  · rw [show i = Fin.last (edges n) from Fin.ext hz,advance_last]
    exact h false _ (show 0 < n+1-r from by omega)
  have ht := advance_below i (by omega)
  apply h b
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hi ⊢ <;> omega

def cutIndex (n : ℕ) : Fin (edges n+1) := ⟨n+2,by unfold edges; omega⟩

def advanceCut (R : Gate α d) (n : ℕ) (X : Joint α d (edges n+1)) :=
  turnBy (R.Rg (cutIndex n))ᴴ (advanceJoint α d _ X)

def retreatCut (R : Gate α d) (n : ℕ) (X : Joint α d (edges n+1)) :=
  (advanceJoint α d _).symm (turnBy (R.Rg (cutIndex n)) X)

lemma Middle.vertex (R : Gate α d) (hr : 1 ≤ r) :
    Middle n r (R.Rg (cutIndex n)) := by
  intro b i hi
  exact (R.comm_Rg_of_ne (j:=i) (i:=cutIndex n) (by
    intro e
    have := congrArg Fin.val e
    cases b <;> simp only [cutIndex,Bool.false_eq_true,ite_false,ite_true] at hi this <;> omega)).1

lemma Middle.forward (h : Middle n r X) (hr : r ≤ n) (R : Gate α d) :
    Middle n (r+1) (advanceCut R n X) := by
  have hv := Middle.vertex (n:=n) (r:=r+1) R (by omega)
  rw [advanceCut,turnBy,conjTranspose_conjTranspose]
  exact (hv.adjoint.mul (h.advance hr)).mul hv

lemma Middle.backward (h : Middle n r X) (hl : 1 ≤ r) (hr : r ≤ n) (R : Gate α d) :
    Middle n (r+1) (retreatCut R n X) := by
  have hv := Middle.vertex (n:=n) R hl
  exact ((hv.mul h).mul hv.adjoint).retreat hr

lemma LocalCut.advance {A : CutSeries α d} (h : LocalCut A) :
    LocalCut (fun n => advanceJoint α d _ (A n)) := by
  obtain ⟨r,hr⟩ := h.support
  obtain ⟨M,hM⟩ := h.bound
  refine ⟨⟨r+1,?_⟩,⟨M,?_⟩⟩
  · filter_upwards [hr,eventually_ge_atTop r] with n h hn using h.advance hn
  · filter_upwards [hM] with n h
    exact (NonUnitalStarAlgHom.norm_apply_le (advanceJoint _ _ _).toStarAlgHom _).trans h

lemma LocalCut.forward {A : CutSeries α d} (h : LocalCut A) (R : Gate α d) :
    LocalCut (fun n => advanceCut R n (A n)) := by
  obtain ⟨r,hr⟩ := h.support
  obtain ⟨M,hM⟩ := h.advance.bound
  refine ⟨⟨r+1,?_⟩,⟨M,?_⟩⟩
  · filter_upwards [hr,eventually_ge_atTop r] with n h hn using h.forward hn R
  · filter_upwards [hM] with n h
    exact (turnBy_norm (U:=(R.Rg (cutIndex n))ᴴ) (by
      rw [conjTranspose_conjTranspose,(R.Rg_unitary _).2]) _).trans h

lemma LocalCut.backward {A : CutSeries α d} (h : LocalCut A) (R : Gate α d) :
    LocalCut (fun n => retreatCut R n (A n)) := by
  obtain ⟨r,hr⟩ := h.support
  obtain ⟨M,hM⟩ := h.bound
  refine ⟨⟨r+1+1,?_⟩,⟨M,?_⟩⟩
  · filter_upwards [hr,eventually_ge_atTop (r+1)] with n h hn
    exact (h.weaken (Nat.le_succ r)).backward (by omega) hn R
  · filter_upwards [hM] with n h
    exact (NonUnitalStarAlgHom.norm_apply_le (advanceJoint α d (edges n)).symm.toStarAlgHom _).trans
      ((turnBy_norm (R.Rg_unitary (cutIndex n)).1 _).trans h)

end Auxiliary
end Kpz.ThermalTransport
