import Kpz.ThermalCurrent.VertexShiftExtend
import Kpz.ThermalRegister.CutPreserve

/-!
# The open Gibbs state is asymptotically invariant under translation past the cut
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


abbrev nextCut (R : Gate α d) (A : CutSeries α d) : CutSeries α d :=
  fun n => advanceCut R n (A n)

abbrev prevCut (R : Gate α d) (A : CutSeries α d) : CutSeries α d :=
  fun n => retreatCut R n (A n)

lemma next_prev (R : Gate α d) (A : CutSeries α d) : nextCut R (prevCut R A) = A := by
  funext n
  rw [nextCut,prevCut,advanceCut,retreatCut,StarAlgEquiv.apply_symm_apply,
    turnBy_remove (R.Rg_unitary _).1]

lemma prev_next (R : Gate α d) (A : CutSeries α d) : prevCut R (nextCut R A) = A := by
  funext n
  rw [prevCut,nextCut,retreatCut,advanceCut,turnBy_restore (R.Rg_unitary _).2,
    StarAlgEquiv.symm_apply_apply]

lemma advance_cut_pair (R : Gate α d) (X Y : Joint α d (edges n+1)) :
    advanceCut R n (Xᴴ * Y) = (advanceCut R n X)ᴴ * advanceCut R n Y := by
  have hv : (R.Rg (cutIndex n))ᴴᴴ * (R.Rg (cutIndex n))ᴴ = 1 := by
    rw [conjTranspose_conjTranspose,(R.Rg_unitary _).2]
  have hs : advanceJoint α d _ Xᴴ = (advanceJoint α d _ X)ᴴ := map_star _ _
  rw [advanceCut,map_mul,hs,turnBy_mul hv,turnBy_star]
  rfl

end Auxiliary

namespace Train

variable [Nonempty α] {U : Train η R} {A D : CutSeries α d}

lemma cut_step (U : Train η R) (n : ℕ) :
    turnBy (R.Rg (cutIndex n)) (U.centre n) = U.cut (edges n) (n+3) := by
  rw [centre,cut,cut,turnBy_comp,R.Uk_succ (show n+2 < edges n+1 by unfold edges; omega)]
  rfl

lemma FixedEnds.advance_expect (h : U.FixedEnds) (β : ℝ) (ha : LocalCut A) :
    Tendsto (fun n => gibbs (U.centre n) β (advanceCut R n (A n)) -
      gibbs (U.centre n) β (A n)) atTop (𝓝 0) := by
  have ht := (h.extend_cut false β ha).sub (h.extend_cut true β ha.advance)
  rw [sub_zero] at ht
  obtain ⟨r,hr⟩ := ha.support
  refine ht.congr' ?_
  filter_upwards [hr,eventually_ge_atTop r] with n hn hnr
  have he := hn true (Fin.last (edges n))
    (show n+1+r+1 ≤ edges n from by unfold edges; omega)
  have hu := R.Rg_unitary (cutIndex n)
  rw [turnBy_gibbs hu.1 β (U.centre n) (advanceCut _ _ _),advanceCut,turnBy_restore hu.2,
    cut_step,show addStart true = 0 from rfl,advance_joint_pads he]
  exact sub_sub_sub_cancel_left _ _ _

lemma FixedEnds.next_pair (h : U.FixedEnds) (β : ℝ) (ha : LocalCut A) (hd : LocalCut D) :
    Tendsto (fun n => gibbs (U.centre n) β ((nextCut R A n)ᴴ * nextCut R D n) -
      gibbs (U.centre n) β ((A n)ᴴ * D n)) atTop (𝓝 0) := by
  simpa only [nextCut,advance_cut_pair] using h.advance_expect β (ha.adjoint.mul hd)

lemma FixedEnds.prev_pair (h : U.FixedEnds) (β : ℝ) (ha : LocalCut A) (hd : LocalCut D) :
    Tendsto (fun n => gibbs (U.centre n) β ((prevCut R A n)ᴴ * prevCut R D n) -
      gibbs (U.centre n) β ((A n)ᴴ * D n)) atTop (𝓝 0) := by
  have ht := h.next_pair (A:=prevCut R A) (D:=prevCut R D) β (ha.backward R) (hd.backward R)
  rw [next_prev,next_prev] at ht
  have hs := ht.neg
  rw [neg_zero] at hs
  exact hs.congr' (Eventually.of_forall fun n => neg_sub _ _)

end Train
end Kpz.ThermalTransport
