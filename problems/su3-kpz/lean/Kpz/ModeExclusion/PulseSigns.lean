import Kpz.ModeExclusion.PulseThin

/-!
# Passing either way through a narrow row

For the positive direction the predicted scalar change pairs the spin
cut with the output plane. Replacing that plane by its input costs at
most the square of the averaged spin cut. In the reverse direction
unitarity identifies that same prediction with the input-plane formula,
with no extra error.
-/
noncomputable section

open Matrix Finset Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre
open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.LaxFamily
open scoped InnerProductSpace

namespace Kpz.ModeExclusion.Quantum

variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d}
  {T U : Hs d →L[ℂ] Hs d} {A B : Fin n → Hs d}

def price (k : ℕ) (r : ℝ) (B : Fin n → Hs d) :=
  ‖field k (2*((n:ℂ)/r)) B‖^2

def discrepancy (hu : Regular U) (A B : Fin n → Hs d)
    (k m L : ℕ) (r : ℝ) (Y : TraceSpace d) :=
  ‖hu.act Y - Y -
    edgePair k m L (field k ((n:ℂ)/r) A) (field k (2*((n:ℂ)/r)) B)‖

lemma plane_cost (ht : SpinRow S T A) (hu : SpinRow S U B) (hc : Commute T U)
    (k : ℕ) (c : ℂ) :
    ‖field k c (fun i => U (A i)) - field k c A‖ ≤ ‖field k (2*c) B‖ := by
  rw [←field_equivariant hu.regular hu.shifts,field_transport ht hu hc,norm_smul,
    Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
  have h := norm_sub_le (ht.regular.onSpin n (field k (2*c) B)) (field k (2*c) B)
  rw [LinearIsometry.norm_map] at h
  linarith

lemma discrepancy_positive (ht : SpinRow S T A) (hu : SpinRow S U B) (hc : Commute T U)
    (k m L : ℕ) (r : ℝ) (Y : TraceSpace d) :
    discrepancy hu.regular A B k m L r Y ≤
      discrepancy hu.regular (fun i => U (A i)) B k m L r Y + price k r B := by
  let c : ℂ := (n:ℂ) / r
  let a := field k c A
  let b := field k (2*c) B
  let u := field k c (fun i => U (A i))
  have he : ‖edgePair k m L u b - edgePair k m L a b‖ ≤ ‖b‖^2 := by
    rw [←LinearMap.sub_apply,←map_sub, sq]
    exact (edgePair_norm _ _ _ _ _).trans
      (mul_le_mul_of_nonneg_right (plane_cost ht hu hc k c) (norm_nonneg _))
  exact (norm_sub_le_norm_sub_add_norm_sub _ (edgePair k m L u b) _).trans
    (add_le_add_right he _)

lemma Regular.flip_act (hu : Regular U) (x : TraceSpace d) :
    hu.act (hu.flip.act x) = x := by
  rw [←Regular.act_mul hu hu.flip]
  exact (Regular.act_congr (hu.mul hu.flip) Regular.identity Regular.identity
    (by rw [one_mul];exact hu.unit.2) _).trans (by rw [Regular.act_id,Regular.act_id])

lemma field_neg (k : ℕ) (c : ℂ) (A : Fin n → Hs d) :
    field k c (fun i => -(A i)) = -field k c A := by
  funext i
  simp only [field,Pi.neg_apply,spread,map_neg,cutMean_neg,smul_neg]

lemma discrepancy_negative (hu : SpinRow S U B) (A : Fin n → Hs d)
    (k m L : ℕ) (r : ℝ) (Y : TraceSpace d) :
    discrepancy hu.regular.flip A (fun i => -(star U (B i))) k m L r Y =
      discrepancy hu.regular (fun i => U (A i)) B k m L r Y := by
  rw [discrepancy,discrepancy,←hu.regular.act.norm_map
    (hu.regular.flip.act Y - Y - _),map_sub,map_sub,hu.regular.flip_act,
    hu.edge_equivariant,field_neg]
  have ha (c : ℂ) : (fun i => U (field k c A i)) = field k c (fun i => U (A i)) :=
    field_equivariant hu.regular hu.shifts k c A
  have hb (c : ℂ) : (fun i => U ((-field k c (fun j => star U (B j))) i)) = -field k c B := by
    funext i
    simp only [Pi.neg_apply,field,map_neg,map_smul,spread_equivariant hu.shifts,
      hu.regular.right_inv]
  rw [ha,hb,map_neg,sub_neg_eq_add,←norm_neg,neg_add_rev,neg_sub]
  congr 1
  abel

end Kpz.ModeExclusion.Quantum

