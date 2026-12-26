import Kpz.ThermalCurrent.VertexLaurentPackedPair

/-!
# Physical insertions become the factors of the descending tracial mean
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

variable [NeZero d] {T : Ladder V h} {Q : RationalSquare V} {u : ℝ}
    {A B D : List (Slot (T.rows Q) α)} {i j r : Slot (T.rows Q) α}


namespace Network

variable {W : Network (T.rows Q)}

open Dressing Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalTransport Kpz.Setting

variable {c : Flows} [NeZero m] {η : Bond (d^m)} {R : Gate α (d^m)} {S : Gate β (d^m)}
    {U : Train η R} {U₁ : Train η S}


open Kpz.ThermalState
variable [Nonempty α] [Nonempty β] {P : List (Slot (T.rows Q) β)}

lemma bare_left (R : Gate α (d^m)) (S : Gate β (d^m))
    (X : Joint α d (m*2)) (n : ℕ) :
    includeLeft S (n+2) (rawCut R X n) =
      rawCut (R.stack S) (extendStar _ (auxStar α β) X) n := by
  rw [rawCut,pair_insert_left,rawCut,←ThermalTransport.Auxiliary.extend_first,packPair_lift]

lemma bare_right (R : Gate α (d^m)) (hs : W.Sweeps P S)
    (X : Joint α d (m*2)) (n : ℕ) :
    includeRight S (n+2) (rawCut R X n) = rawCut (S.stack R)
      (turnBy (W.rows (m*2) (P.map (Slot.map (auxStar β α))))ᴴ
        (extendStar _ (siteStar β α) X)) n := by
  rw [rawCut,pair_insert_right,rawCut,←ThermalTransport.Auxiliary.extend_first,
    ←ThermalTransport.Auxiliary.extend_second,hs,packPair_lift,packPair_lift,rows_map,
    turn_map,star_adj]

lemma bare_sort (hs : Separated (B++A))
    (X : Joint α d (m*2)) (n : ℕ) :
    extendStar _ (W.resort hs) (rawCut R (turnBy (W.rows _ B)ᴴ X) n) =
      rawCut (liftGate (W.resort hs) R) (turnBy (W.descFactor _ A B)ᴴ X) n := by
  rw [rawCut_lift,resort_turn,turnBy_comp,←conjTranspose_mul,descFactor_eq _ _ hs]

lemma bare_active (R : Gate α (d^m)) (hs : W.Sweeps P S)
    (ha : Separated A) (hp : Separated P) (X : Joint α d (m*2)) (n : ℕ) :
    let f := W.resort (separated_reverse_pair ha hp)
    extendStar _ f (includeRight S (n+2) (rawCut R X n)) =
      rawCut (liftGate f (S.stack R))
        (turnBy (W.descFactor _ (A.map (Slot.map (siteStar β α)))
          (P.map (Slot.map (auxStar β α))))ᴴ (extendStar _ (siteStar β α) X)) n := by
  dsimp only
  rw [bare_right R hs,bare_sort]

lemma bare_passive [Nonempty γ] (R : Gate α (d^m)) (S : Gate β (d^m))
    (f : Emb α γ) (g : Emb β γ) (hc : ∀ X Y, Commute (f X) (g Y))
    (X : Joint α d (m*2)) (n : ℕ) :
    extendStar _ (productStar f g hc) (includeLeft S (n+2) (rawCut R X n)) =
      rawCut (liftGate (productStar f g hc) (R.stack S)) (extendStar _ f X) n := by
  have he : (productStar f g hc).comp (auxStar _ _) = f :=
    StarAlgHom.ext (productStar_aux f g hc)
  rw [bare_left,rawCut_lift,extendStar_comp,he]

lemma bare_avg (R : Gate α (d^m)) (K : ℕ) (X : ℕ → Joint α d (m*2)) :
    avgCut K (fun i => rawCut R (X i)) = rawCut R (avg K X) := by
  funext n
  rw [avgCut_apply]
  simp only [rawCut,cutPair,avg,map_smul,map_sum,turnBy,Matrix.smul_mul,
    Matrix.mul_smul,Finset.sum_mul,Finset.mul_sum]

end Network
end Laurent
end Kpz.ThermalCurrent
