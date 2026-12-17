import Kpz.ThermalCurrent.VertexLaurentSlide
import Kpz.ThermalCurrent.VertexLaurentObserved
import Kpz.ThermalRegister.CutTrace

/-!
# Partial trace with a register in the middle

Taking the normalized trace over the fresh register commutes with
arbitrary changes of the earlier register representation. We will use
this both to add spectators and to remove an inactive factor.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Profile Kpz.ThermalRegister

namespace Laurent

variable {β γ δ : Type} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {t k : ℕ}

open Kpz.Yangian.Mixed
open PowerSeries (coeff)

open ShortRoot

open Kpz.Lax Kpz.Profile.Cut Kpz.Rows.Finite

variable {m n : ℕ}

open Kpz.ThermalTransport.Auxiliary

variable {T : Ladder V h} {Q : RationalSquare V} {u : ℝ}
    {A B D : List (Slot T α)} {i j r : Slot T α}

variable [NeZero d]


def eraseMiddle (Z : PairM (α × β) γ) : PairM α γ := Mixed.action γ trRL Z

lemma middle_entry (Z : PairM (α × β) γ) (i j : γ) :
    blkM (eraseMiddle Z) i j = trR (blkM Z i j) := rfl

lemma multiply_blocks (A B : PairM α β) (i j : β) :
    blkM (A*B) i j = ∑ k, blkM A i k * blkM B k j := by
  ext a b
  simp only [blkM,Matrix.of_apply,Matrix.mul_apply,Matrix.sum_apply,Fintype.sum_prod_type]
  rw [Finset.sum_comm]

lemma middle_left (X : PairM α γ) (Z : PairM (α × β) γ) :
    eraseMiddle (Mixed.left α β γ X * Z) = X * eraseMiddle Z := by
  apply blkM_ext
  intro i j
  rw [middle_entry,multiply_blocks,multiply_blocks,trR_sum]
  apply sum_congr rfl
  intro k _
  rw [middle_entry]
  exact trR_kron_mul (blkM X i k) _

lemma middle_right (Z : PairM (α × β) γ) (X : PairM α γ) :
    eraseMiddle (Z * Mixed.left α β γ X) = eraseMiddle Z * X := by
  apply blkM_ext
  intro i j
  rw [middle_entry,multiply_blocks,multiply_blocks,trR_sum]
  apply sum_congr rfl
  intro k _
  rw [middle_entry]
  exact trR_mul_kron _ (blkM X k j)

lemma middle_turn (X : PairM α γ) (Z : PairM (α × β) γ) :
    eraseMiddle (turnBy (Mixed.left α β γ X) Z) = turnBy X (eraseMiddle Z) := by
  rw [turnBy,left_adj,middle_right,middle_left]
  rfl

lemma trim_extend (f : Emb α δ) (M : PairM α β) :
    trR (extendStar β f M) = f (trR M) := by
  have hh {ι : Type} [Fintype ι] [DecidableEq ι] (Y : PairM ι β) :
      trR Y = (Fintype.card β:ℂ)⁻¹ • ∑ i, blkM Y i i := by
    ext i j
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply]
    rfl
  rw [hh,hh M,map_smul,map_sum]
  rfl

lemma middle_extend (f : Emb α δ) (Z : PairM (α × β) γ) :
    eraseMiddle (extendStar γ (extendStar β f) Z) = extendStar γ f (eraseMiddle Z) := by
  apply blkM_ext
  intro i j
  rw [middle_entry,extendStar_entry,extendStar_entry,middle_entry,trim_extend]

lemma middle_trace [Nonempty α] [Nonempty β] (Z : PairM (α × β) γ) : ntr (eraseMiddle Z) = ntr Z := by
  let a : Unit → Type := fun _ => α
  let b : Unit → Type := fun _ => β
  let Y : Table (Pair a b) γ := table fun _ => Z
  have he := ntr_traceOut () Y
  rw [pack_output] at he
  exact he

lemma left_extend (f : Emb α δ) (X : PairM α γ) :
    extendStar γ (extendStar β f) (Mixed.left α β γ X) =
      Mixed.left δ β γ (extendStar γ f X) := by
  apply blkM_ext
  intro i j
  rw [extendStar_entry]
  exact extendStar_aux β f (blkM X i j)

lemma right_extend (f : Emb α δ) (X : PairM β γ) :
    extendStar γ (extendStar β f) (Mixed.right α β γ X) = Mixed.right δ β γ X := by
  apply blkM_ext
  intro i j
  rw [extendStar_entry]
  exact extendStar_site f (blkM X i j)

lemma turn_map (f : Emb α β) (X Y : Mat α) :
    f (turnBy X Y) = turnBy (f X) (f Y) := by
  rw [turnBy,map_mul,map_mul,star_adj]
  rfl

def passageGate (W : PairM α β) (U : PairM β γ) :=
  auxHom (α×β) γ W * (Mixed.right α β γ U)ᴴ

lemma passage_map (f : Emb α δ) (W : PairM α β) (U : PairM β γ) :
    extendStar γ (extendStar β f) (passageGate W U) =
      passageGate (extendStar β f W) U := by
  rw [passageGate,map_mul,extendStar_aux,star_adj,right_extend]
  rfl

lemma observe_eq (W : PairM α β) (U : PairM β γ) (X : PairM α γ) :
    observe W U X =
      eraseMiddle (turnBy (passageGate W U) (Mixed.left α β γ X)) := by
  rw [passageGate,← turnBy_comp,turnBy,turnBy,conjTranspose_conjTranspose]
  rfl

lemma observe_natural (f : Emb α δ) (W : PairM α β) (U : PairM β γ) (X : PairM α γ) :
    extendStar γ f (observe W U X) =
      observe (extendStar β f W) U (extendStar γ f X) := by
  rw [observe_eq,observe_eq,← middle_extend,turn_map,passage_map,left_extend]

lemma observe_power (f : Emb α δ) (W : PairM α β) (U : PairM β γ) (X : PairM α γ)
    (n : ℕ) : extendStar γ f ((observe W U ^ n) X) =
      (observe (extendStar β f W) U ^ n) (extendStar γ f X) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,observe_natural,ih]

end Laurent
end Kpz.ThermalCurrent
