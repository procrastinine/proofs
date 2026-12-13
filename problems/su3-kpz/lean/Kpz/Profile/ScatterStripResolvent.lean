import Kpz.Profile.ScatterStripPoles
import Kpz.Profile.ScatterRational
import Kpz.Experiment.MeasurementSpectrum

/-!
# A common denominator for the shifted resolvent

Multiplication by the product of the possible simple poles turns
the resolvent into a polynomial matrix. All multiplicities disappear
because the total spin is Hermitian.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.CurrentBound Kpz.Experiment

namespace Kpz.Profile.Scatter

variable {m n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

lemma PolyBound.pow {f : ℝ → ℂ} (h : PolyBound n f) (k : ℕ) :
    PolyBound (k*n) (fun t => f t ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact PolyBound.const _
  | succ k ih =>
    simp only [pow_succ, Nat.succ_mul]
    exact ih.mul h

lemma MatrixBound.mono {M : ℝ → Matrix ι κ ℂ} (h : MatrixBound m M) (he : m ≤ n) :
    MatrixBound n M := fun i j => (h i j).mono he

lemma MatrixBound.mul_left {M : ℝ → Matrix ι κ ℂ} (h : MatrixBound n M) (A : Matrix ι ι ℂ) :
    MatrixBound n (fun t => A * M t) := by
  simpa only [zero_add] using (MatrixBound.const (n := 0) A).mul h

lemma MatrixBound.mul_right {M : ℝ → Matrix κ ι ℂ} (h : MatrixBound n M) (A : Matrix ι ι ℂ) :
    MatrixBound n (fun t => M t * A) := h.mul (MatrixBound.const (n := 0) A)

lemma MatrixBound.diag {f : ℝ → ι → ℂ} (h : ∀ i, PolyBound n (fun t => f t i)) :
    MatrixBound n (fun t => diagonal (f t)) := by
  intro i j
  rcases eq_or_ne i j with hj|hj
  · simpa only [hj, diagonal_apply_eq] using h j
  simp only [diagonal_apply_ne _ hj]
  exact PolyBound.const _

lemma MatrixBound.basis_symm {V : Matrix ι ι ℂ} {M : ℝ → Matrix ι ι ℂ}
    (h : MatrixBound n M) (hv : V.IsHermitian) :
    MatrixBound n (fun t => (inChargeBasis hv).symm (M t)) := by
  simp only [inChargeBasis, Unitary.conjStarAlgAut_symm, Unitary.conjStarAlgAut_apply]
  exact (h.mul_left _).mul_right _

def poleProduct (S : Finset ℝ) (z : ℂ) := ∏ r ∈ S, ((r:ℂ)+z)

lemma poleProduct_bound (S : Finset ℝ) {f : ℝ → ℂ} (hf : PolyBound 1 f) :
    PolyBound S.card (fun t => poleProduct S (f t)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [poleProduct, prod_empty]
    exact PolyBound.const _
  | @insert r S hr ih =>
    simp only [poleProduct, prod_insert hr, card_insert_of_notMem hr, Nat.add_comm S.card 1]
    exact ((PolyBound.const _).add hf).mul ih

open scoped Classical in
def clearedInverse {V : Matrix ι ι ℂ} (S : Finset ℝ) (hv : V.IsHermitian) (z : ℂ) :=
  (inChargeBasis hv).symm (diagonal fun i => poleProduct (S.erase (hv.eigenvalues i)) z)

lemma clearedInverse_mul {V : Matrix ι ι ℂ} {S : Finset ℝ} (hv : V.IsHermitian)
    (hh : ∀ i, hv.eigenvalues i ∈ S) (z : ℂ) :
    clearedInverse S hv z * (V + z • 1) = poleProduct S z • 1 := by
  classical
  apply (inChargeBasis hv).injective
  change inChargeBasis hv _ = inChargeBasis hv _
  rw [map_mul, clearedInverse, StarAlgEquiv.apply_symm_apply, map_add,
    inChargeBasis_charge, map_smul, map_smul, map_one, ← diagonal_one,
    ← diagonal_smul, ← diagonal_smul, diagonal_add, diagonal_mul_diagonal]
  congr 1
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, mul_one, poleProduct]
  exact prod_erase_mul _ _ (hh i)

lemma clearedInverse_bound {V : Matrix ι ι ℂ} (S : Finset ℝ) (hv : V.IsHermitian)
    {f : ℝ → ℂ} (hf : PolyBound 1 f) :
    MatrixBound S.card (fun t => clearedInverse S hv (f t)) := by
  classical
  apply MatrixBound.basis_symm _ hv
  apply MatrixBound.diag
  intro i
  exact (poleProduct_bound _ hf).mono (card_le_card (erase_subset _ _))

end Kpz.Profile.Scatter
