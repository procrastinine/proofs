import Kpz.ThermalCells.PhysicalSlide
import Kpz.ThermalCells.EncodeGate
import Kpz.ThermalCells.FlowComparison
import Kpz.ThermalCurrent.VertexTrain

/-!
# A train for an arbitrary finite flow

The local identity for the blocked bond has the same form as the
Sutherland identity for a single interaction. The usual train argument
therefore applies unchanged at every volume, including a single cell.
-/

noncomputable section

open Fin.NatCast
open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Cells

open Periodic

namespace Displacement

variable {α : Type} [Fintype α] [DecidableEq α]
variable {N d L m n r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {Q : RationalSquare V}

    {R : Gate α d} {K : ℝ → PairM α (Fin d)}

open Kpz.ThermalHierarchy Kpz.ThermalCurrent Kpz.ThermalState Kpz.ThermalTransport

lemma commutator {ι : Type} [Fintype ι] [DecidableEq ι] {P S A B H : Mat ι}
    (hp : Pᴴ*P = 1) (hs : Sᴴ*S = 1)
    (h : Ad (S*P) (H+A) = Ad S B + H) :
    Complex.I • adM H (S*P) =
      (-Complex.I) • (S*B) * P - S * ((-Complex.I) • (P*A)) := by
  have hu : (S*P)ᴴ*(S*P) = 1 := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Pᴴ Sᴴ S,hs,Matrix.mul_one,hp]
  have he := congrArg (fun Z => Z * (S*P)) h
  dsimp only [Ad] at he
  rw [Matrix.mul_assoc _ (S*P)ᴴ,hu,Matrix.mul_one,Matrix.add_mul,← Matrix.mul_assoc _ S P,
    Matrix.mul_assoc _ Sᴴ,hs,Matrix.mul_one,Matrix.mul_add] at he
  rw [ad_apply,Matrix.smul_mul,Matrix.mul_smul,neg_smul,neg_smul,neg_sub_neg,
    ← smul_sub,← Matrix.mul_assoc S P A]
  exact congrArg (Complex.I • ·) (sub_eq_sub_iff_add_eq_add.mpr
    ((add_comm ..).trans (he.symm.trans (add_comm ..))))

def endpointTangent (Q : RationalSquare V) (R : Gate α d) (K : ℝ → PairM α (Fin d))
    (m : ℕ) [NeZero m] (c : Flows) :=
  (-Complex.I) • ((cellGate R m).R * encodeRegister α d m (endCorrection Q K m c))

variable [NeZero m] [NeZero d] {c : Flows}

theorem Intertwines.relation (h : Intertwines Q R K) (hc : width c ≤ m) :
    TraceTrain.Relation (Q.localTerm hc).bond (cellGate R m) (endpointTangent Q R K m c) := by
  let S := cellSweep (L := 2) R m
  have hu (p : Fin 2) : (S p)ᴴ * S p = 1 := by
    unfold S cellSweep
    rw [← inCell_star,← map_mul,R.Ug_unitary.1,map_one]
  have he := commutator (hu 0) (hu 1) (h.flow hc)
  have he' := congrArg (pairMap α d m) he
  simp only [S,cellSweep,ad_apply,map_smul,map_mul,map_sub,pairMap_left,pairMap_right] at he'
  have hz (X : ChainOp d (m*2)) :
      pairMap α d m (siteHom α _ X) = emb23 (twoMap d m X) := by
    rw [emb23_site]
    exact extend_site _ _
  simp only [hz] at he'
  rw [TraceTrain.Relation,endpointTangent,emb12_smul,emb13_smul,emb12_mul,emb13_mul]
  exact he'

theorem Intertwines.train [Nonempty α] (h : Intertwines Q R K) (hc : width c + 1 ≤ m) :
    ∃ T : Train (Q.cellEnergy hc) (cellGate R m), T.B = ‖endpointTangent Q R K m c‖ :=
  (h.relation (Nat.le_of_succ_le hc)).train rfl

end Displacement
end Kpz.Yangian.Cells
