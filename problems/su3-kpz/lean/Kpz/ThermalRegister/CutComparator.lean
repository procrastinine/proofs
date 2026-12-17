import Kpz.ThermalRegister.CutRatios
import Kpz.ThermalRegister.CutInsertion

/-!
# Uniform comparison of the cut and split Gibbs norms

Turning the half sweep sends the cut to a full free box with a far
endpoint, and the split box with its near endpoint to two free halves
with a far endpoint. A single missing bond separates the free boxes.
Thus the comparison cost only needs the endpoint bound, the bond and
the inverse temperature.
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

variable [NeZero d] (η : Bond d) (β B : ℝ)

def splitPrice : ℝ :=
  let a := 2 * price η (-β) B
  a * correctionBound η (-β) * a * a

def splitCost := splitPrice η (β/2) B * Real.sqrt (splitPrice η β B)

lemma splitPrice_pos : 0 < splitPrice η β B := by
  have ha := price_pos η (-β) B
  have hc := lt_of_lt_of_le zero_lt_one (one_le_correctionBound η (-β))
  unfold splitPrice
  positivity

lemma splitCost_pos : 0 < splitCost η β B :=
  mul_pos (splitPrice_pos _ _ _) (Real.sqrt_pos.mpr (splitPrice_pos _ _ _))

lemma splitPrice_mono {A B : ℝ} (h : A ≤ B) : splitPrice η β A ≤ splitPrice η β B := by
  have hc := lt_of_lt_of_le zero_lt_one (one_le_correctionBound η (-β))
  dsimp only [splitPrice,price]
  gcongr

lemma splitCost_mono {A B : ℝ} (h : A ≤ B) : splitCost η β A ≤ splitCost η β B :=
  mul_le_mul (splitPrice_mono _ _ h) (Real.sqrt_le_sqrt (splitPrice_mono _ _ h))
    (Real.sqrt_nonneg _) (splitPrice_pos _ _ _).le

end Auxiliary

namespace Train

variable [NeZero d] [Nonempty α] {η : Bond d} (T : Train η R) (β : ℝ)

lemma split_ratios (n : ℕ) :
    RatioBound (T.centre n) (splitFree η α n) β (splitPrice η β T.B) := by
  have hm := (T.local_term (edges n) true).ratioBound η β
  have hf := free_split_ratioBound (α:=α) η β n
  have hh := (T.local_term (halfEdges true n) true).halfBound (b:=true) (n:=n) η β
  have hn := (T.local_term (halfEdges true n) false).halfBound (b:=true) (n:=n) η β
  have he := (hm.symm.trans hf).trans hh
  rw [← T.to_boundary true (show n+2 ≤ edges n+1 by unfold edges; omega),
    ← T.slide_padded true n] at he
  exact (he.undo (outward_unit _ _ _)).trans hn.symm

lemma rms_to_split (n : ℕ) (X : Joint α d (edges n+1)) :
    thermalNorm (splitFree η α n) β X ≤ splitCost η β T.B * T.rms β n X :=
  (T.split_ratios β n).compare (T.split_ratios (β/2) n) (T.centre_herm _)
    (splitFree_herm _ _) _

lemma split_to_rms (n : ℕ) (X : Joint α d (edges n+1)) :
    T.rms β n X ≤ splitCost η β T.B * thermalNorm (splitFree η α n) β X :=
  (T.split_ratios β n).symm.compare (T.split_ratios (β/2) n).symm
    (splitFree_herm _ _) (T.centre_herm _) _

end Train
end Kpz.ThermalTransport
