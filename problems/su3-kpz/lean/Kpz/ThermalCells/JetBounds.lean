import Kpz.YangianBoundary.Cost
import Kpz.ThermalCells.JetConjugation
import Kpz.ThermalTransport.TrainCost

/-!
# Bounds for the derivatives of a unitary conjugation

These estimates use operator norms so that the dimension of the
moving representation never occurs in the constants.
-/

noncomputable section

open Fin.NatCast
open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open scoped Kronecker

namespace Kpz.Yangian.Cells

open Periodic

namespace Displacement

open Kpz.ThermalTransport.Auxiliary
open BoundaryRow
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {n : ℕ} {A B s : ℝ} {f g : ℝ → Mat ι}

section Jet
open scoped Matrix.Norms.Operator

lemma smooth_product (hf : Smooth f) (hg : Smooth g) :
    Smooth (fun t => f t * g t) := hf.mul hg

omit [DecidableEq ι] in
lemma jet_neg (i : ℕ) : BoundaryRow.jet (fun t => -f t) i = -(BoundaryRow.jet f i) :=
  iteratedDeriv_fun_neg i f 0

lemma jet_map (M : Mat ι →ₐ[ℂ] Mat κ) (hf : Smooth f) (i : ℕ) :
    BoundaryRow.jet (fun t => M (f t)) i = M (BoundaryRow.jet f i) :=
  iterated_linear (M.toLinearMap.restrictScalars ℝ) hf i 0

omit [DecidableEq ι] in
lemma jet_deriv (i : ℕ) : BoundaryRow.jet (deriv f) i = BoundaryRow.jet f (i+1) := by
  rw [BoundaryRow.jet,BoundaryRow.jet,iteratedDeriv_succ']
  rfl

omit [DecidableEq ι] in
lemma jet_zero : BoundaryRow.jet f 0 = f 0 := by rw [BoundaryRow.jet,iteratedDeriv_zero]

end Jet
open scoped Matrix.Norms.L2Operator

/-- Bound all derivatives through order `n` at zero in operator norm. -/
def BoundedJets (n : ℕ) (f : ℝ → Mat ι) (A : ℝ) : Prop :=
  ∀ i ≤ n, ‖BoundaryRow.jet f i‖ ≤ A

namespace BoundedJets

lemma nonneg (h : BoundedJets n f A) : 0 ≤ A :=
  (norm_nonneg _).trans (h 0 (Nat.zero_le _))

lemma of_le (h : BoundedJets n f A) (hab : A ≤ B) : BoundedJets n f B :=
  fun i hi => (h i hi).trans hab

lemma neg (h : BoundedJets n f A) : BoundedJets n (fun t => -f t) A := by
  intro i hi
  rw [jet_neg,norm_neg]
  exact h i hi

lemma adjoint (h : BoundedJets n f A) (hf : Smooth f) :
    BoundedJets n (fun t => (f t)ᴴ) A := by
  intro i hi
  rw [BoundaryRow.jet,iterated_star hf]
  change ‖star (BoundaryRow.jet f i)‖ ≤ A
  exact (norm_star _).le.trans (h i hi)

lemma map (h : BoundedJets n f A) (hf : Smooth f)
    (M : Mat ι →ₐ[ℂ] Mat κ) (hm : ∀ X, ‖M X‖ ≤ ‖X‖) :
    BoundedJets n (fun t => M (f t)) A := by
  intro i hi
  rw [jet_map M hf]
  exact (hm _).trans (h i hi)

lemma mul (h : BoundedJets n f A) (k : BoundedJets n g B)
    (hf : Smooth f) (hg : Smooth g) :
    BoundedJets n (fun t => f t * g t) (2 ^ n * A * B) := by
  intro i hi
  have hA := h.nonneg
  have hB := k.nonneg
  rw [jet_mul hf hg]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ j ∈ range (i+1), (i.choose j:ℝ) * A * B := by
      refine Finset.sum_le_sum fun j hj => (norm_mul_le ..).trans (mul_le_mul
        ((norm_nsmul_le ..).trans (mul_le_mul_of_nonneg_left (h _ ?_) (by positivity)))
        (k _ (le_trans (Nat.sub_le _ _) hi)) (norm_nonneg _) (by positivity))
      exact le_trans (Nat.le_of_lt_succ (mem_range.mp hj)) hi
    _ = 2 ^ i * A * B := by
      rw [← Finset.sum_mul,← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose]
      push_cast
      rfl
    _ ≤ _ := by gcongr; norm_num

lemma ad (h : BoundedJets n f A) (k : BoundedJets n g B)
    (hf : Smooth f) (hg : Smooth g) :
    BoundedJets n (fun t => Ad (f t) (g t)) (2 ^ n * (2 ^ n * A * B) * A) :=
  (h.mul k hf hg).mul (h.adjoint hf) (smooth_product hf hg) (smooth_star hf)

lemma source_bound [Nonempty ι] (hf : Smooth f) (hu : (f 0)ᴴ * f 0 = 1)
    (hs : 1 ≤ s) (h : BoundedJets n (deriv f) (A/s)) :
    BoundedJets n (source f) (2 ^ n * (1+A) * (A/s)) := by
  have hs' : 0 < s := zero_lt_one.trans_le hs
  have hA : 0 ≤ A := by simpa using (le_div_iff₀ hs').mp h.nonneg
  have h0 : BoundedJets n f (1+A) := by
    rintro (_|i) hi
    · rw [jet_zero,norm_unitary hu]
      exact le_add_of_nonneg_right hA
    · rw [← jet_deriv]
      exact (h i (Nat.le_of_succ_le hi)).trans
        ((div_le_self hA hs).trans (le_add_of_nonneg_left zero_le_one))
  exact ((h0.adjoint hf).mul h (smooth_star hf) (smooth_deriv hf)).neg

end BoundedJets

end Displacement
end Kpz.Yangian.Cells
