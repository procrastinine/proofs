import Kpz.ThermalCorrected.EndView
import Kpz.ThermalCorrected.ChargeBound
import Kpz.ThermalCorrected.SingleRow

/-!
# A one-row trial from a local train identity

The field at either end may act on several sites. Conservation of
spin for the incoming field and support of the outgoing field give
both charge identities without information about the interior of
the product.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

open Kpz.ThermalCurrent Kpz.Yangian.Corrected.Window Weighted

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : One d}
    {H J : M ι} {a m : ℕ} {ε : ℝ}

variable {w s : ℕ} {X Y : Joint α d (edges n+1)}
    {T : M α} {i : ℕ → Fin (edges n)}

lemma CentralBlock.weaken (hi : CentralBlock i N (r+w)) : CentralBlock i N r := by
  refine ⟨fun j hj => ?_,hi.step⟩
  have hs := hi.inside j hj
  unfold Inside at *
  omega

omit [Nonempty α] in
lemma compatible.of_left (hi : CentralBlock i N (r+w))
    (hx : InBall (endSite false (edges n)) (2*w) X)
    (hs : Commute X (auxHom α _ T + siteHom α _ (∑ j : Fin (edges n+1), loc j q))) :
    compatible X q T i N := by
  apply compatible.incoming hs
  intro a ha j hj
  have hb := (hi.inside a ha).1
  exact Kpz.LaxFamily.SU_comm_siteHom (hx j (by
    simp only [offset,endSite,Bool.false_eq_true,ite_false]
    omega)) _

omit [Nonempty α] in
lemma compatible.of_right (hi : CentralBlock i N (r+w))
    (hy : InBall (endSite true (edges n)) (2*w) Y) : compatible Y q 0 i N := by
  apply compatible.outgoing
  intro a ha j hj
  have hb := (hi.inside a ha).2
  exact Kpz.LaxFamily.SU_comm_siteHom (hy j (by
    simp only [offset,endSite,ite_true,Fin.val_last]
    omega)) _

def SingleRow.of_local (U : unitary (Joint α d (edges n+1))) (k : ℝ)
    (hi : CentralBlock i N (r+w)) (hw : w ≤ n) (hn : edges n+1 ≤ 8*N)
    (hx : InBall (endSite false (edges n)) (2*w) X)
    (hy : InBall (endSite true (edges n)) (2*w) Y)
    (hh : Xᴴ=X) (hg : Yᴴ=Y) (hb : ‖X‖ ≤ B) (hc : ‖Y‖ ≤ B)
    (hs : Commute X (auxHom α _ T + siteHom α _ (∑ j : Fin (edges n+1), loc j q)))
    (he : ‖(U : Joint α d (edges n+1)) * (free η α (edges n)+X) -
      (free η α (edges n)+Y) * U‖ * (s:ℝ)^40 ≤ 1) :
    SingleRow η q (B+↑(2*w)*‖η.h‖) k s r N where
  α := α
  n := n
  i := i
  T := T
  X := X
  Y := Y
  U := U
  size := hn
  locality := ⟨w,hi,hx,hy,hh,hg,hb.trans (le_add_of_nonneg_right (by positivity)),
    hc.trans (le_add_of_nonneg_right (by positivity))⟩
  input := View.of_end hi hw hh hx hb k
  output := View.of_end hi hw hg hy hc k
  left := compatible.of_left hi hx hs
  right := compatible.of_right hi hy
  train := he

end Kpz.ThermalTransport.FiniteRow
