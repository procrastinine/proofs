import Kpz.ThermalRegister.CellTrace

/-!
# Extensive observables on marked cells

A current sees one or two blocks. A distant tensor product
contributes zero whenever its separated factor has zero mean.
This criterion treats additive and ordered observables together
and does not require irreducibility of the cell spin.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}

open Kpz.ThermalState.Block Filter Topology
open scoped MatrixOrder ComplexOrder

variable [NeZero d] {η : Bond d} {h : Two d} {σ β : ℝ} {v y : Fin N → ℝ}

open Kpz.Yangian.Cells Kpz.ThermalTransport Kpz.ThermalHierarchy
namespace Cell

variable {m : ℕ} [NeZero m]

variable {R : Gate α d} {q : One d} {A : Obs d 2}
    {F : ∀ n, Obs d n} {D : ∀ n k, Obs d (n+k)}

def Detached (η : Bond d) (R : Gate α d) (D : ∀ n k, Obs d (n+k)) : Prop :=
  ∀ {n k : ℕ} {P : Obs d n} {Q : Obs d k}, RotationInvariant η R P →
    RotationInvariant η R Q →
      (∀ X, ntr (tensor P Q * (front n k X * D n k)) = 0) ∧
      (∀ Y, ntr (tensor P Q * (back n k Y * D n k)) = 0)

lemma rotated_chain (η : Bond d) (R : Gate α d) (β : ℝ) (l : List ℕ) :
    RotationInvariant η R (chain η β l).mat := by
  induction l with
  | nil => exact fun _ _ _ _ => Commute.one_left _
  | cons j l ih =>
    exact RotationInvariant.tensor (n:=j+1)
      (P:= (interval η β j).mat) (η:=η) (R:=R)
      (fun _ _ h _ => state_invariant η β h j) ih

lemma sees_of_split (hq : CurrentSymmetry η q R) (β : ℝ)
    (he : ∀ n k, F (n+k) = front n k (F n) + back n k (F k) + D n k)
    (hd : Detached η R D) : SeesBond (onChain η β (η.jcur2 q) F) := by
  have hr {P Q : Segment d} {i : ℕ} (hp : RotationInvariant η R P.mat)
      (ht : RotationInvariant η R Q.mat) (hi : i+2 ≤ P.len) :
      Kpz.ThermalState.Block.pairing (η.jcur2 q) F i (P.join Q) = Kpz.ThermalState.Block.pairing (η.jcur2 q) F i P := by
    rw [pairing_head _ _ P Q hi,he,Matrix.mul_add,Matrix.mul_add (front _ _ _),
      ← front_mul,Matrix.mul_add,Matrix.mul_add (tensor P.mat Q.mat),ntr_add,ntr_add,
      tensor_front _ _ _ Q.normalized,tensor_front_back,hp.current_zero hq hi,
      zero_mul,add_zero,(hd hp ht).1 _,add_zero]
    rfl
  have hl {P Q : Segment d} {i : ℕ} (hp : RotationInvariant η R P.mat)
      (ht : RotationInvariant η R Q.mat) (hi : i+2 ≤ Q.len) :
      Kpz.ThermalState.Block.pairing (η.jcur2 q) F (P.len+i) (P.join Q) = Kpz.ThermalState.Block.pairing (η.jcur2 q) F i Q := by
    rw [pairing_tail _ _ P Q hi,he,Matrix.mul_add,Matrix.mul_add (back _ _ _),
      ← back_mul,Matrix.mul_add,Matrix.mul_add (tensor P.mat Q.mat),ntr_add,ntr_add,
      tensor_back _ _ _ P.normalized,(commute_parts _ _).symm.eq,tensor_front_back,
      ht.current_zero hq hi,mul_zero,zero_add,(hd hp ht).2 _,add_zero]
    rfl
  have hv (j : ℕ) : RotationInvariant η R (interval η β j).mat :=
    fun _ _ h _ => state_invariant η β h j
  constructor
  · intro l j js hj hlen
    have h := hl (P:=interval η β j) (Q:=chain η β js) (hv j) (rotated_chain η R β js)
      (i:=l-j-1) (by rw [chain_length]; rw [span] at hlen; omega)
    rw [show (interval η β j).len+(l-j-1) = l by change j+1+(l-j-1)=l; omega] at h
    exact h
  · intro i j js
    simp only [onChain,chain,Segment.join_empty]
    exact hr (hv _) (rotated_chain η R β _) (by change i+2 ≤ i+j+1+1; omega)
  · intro i j js
    simp only [onChain,chain,Segment.join_empty]
    rw [← Segment.join_assoc]
    exact hr (P:=(interval η β i).join (interval η β j))
      ((hv i).tensor (hv j)) (rotated_chain η R β _) (by change i+2 ≤ i+1+(j+1); omega)

lemma sum_of_split (hq : CurrentSymmetry η q R) (β : ℝ) (S : Scale (Z η β))
    (he : ∀ n k, F (n+k) = front n k (F n) + back n k (F k) + D n k)
    (hd : Detached η R D) {C : ℝ} {k : ℕ} {z : ℂ}
    (hF : ∀ n, ‖F n‖ ≤ C * (n:ℝ)^k) (hc : η.Conserves q)
    (hz : Tendsto (fun n => gibbs (chainH η n) β (chainJ η q n * F (edges n+1)))
      atTop (𝓝 z)) :
    HasSum (fun b => ((law η β S).mark b:ℂ) * markedPair η β (η.jcur2 q) F b) z := by
  let L := law η β S
  have hg := sees_of_split hq β he hd
  have hs : Summable (fun b => (L.markRaw b:ℂ) * Mark.eval (onChain η β (η.jcur2 q) F) b) :=
    L.integrable (k:=k) (C:=‖η.jcur2 q‖*C) fun b => by
      rw [markedPair_eq]
      exact markedPair_norm η β _ hF b
  have hu : Tendsto (fun n : ℕ => edges n+1) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun n => by unfold edges; dsimp; omega) tendsto_id
  have hf : Tendsto (fun n => L.allPieces (onChain η β (η.jcur2 q) F) (n+1) (n+1+n+2))
      atTop (𝓝 ((L.c:ℂ)*z)) := by
    refine ((L.complex_converges.comp hu).mul hz).congr' (Eventually.of_forall fun n => ?_)
    simp only [L,show n+1+n+2 = edges n+1 by unfold edges; omega,Function.comp_apply,
      pieces_pairing,chainH,current_at_center hc]
  exact (L.marked_sum hg hs (tendsto_add_atTop_nat 1) tendsto_id hf).congr_fun fun b =>
    by rw [markedPair_eq]

end Cell
end Kpz.ThermalRegister.Response

