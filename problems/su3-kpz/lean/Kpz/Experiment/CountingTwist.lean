import Kpz.Experiment.CountingTwistBase
import Kpz.Experiment.MeasurementSpectrum

/-! The transfer-law characteristic function as a normalized trace of the counting cocycle. -/
noncomputable section
open Matrix NormedSpace MeasureTheory
open scoped Matrix.Norms.Operator ComplexConjugate
namespace Kpz.Experiment

open Kpz.Rows Kpz.Rows.Finite
open Kpz.Lax
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- Relative time evolution for a counting field on the half-chain charge.
The left factor evolves with the twisted Hamiltonian and the right factor
evolves backward with the ordinary interval Hamiltonian. -/
def countingCocycle (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (u t : ℝ) :=
  twistAction (leftCharge q n) u (spinUnitary d (2*n) t) * spinUnitary d (2*n) (-t)

private lemma twistAction_exp {ι : Type*} [Fintype ι] [DecidableEq ι] (Q A : Matrix ι ι ℂ) (u t : ℝ) :
    twistAction Q u (exp (t • (Complex.I • A))) = exp (t • (Complex.I • twistAction Q u A)) := by
  let g : (Matrix ι ι ℂ)ˣ :=
    ⟨chargeRotation Q u,chargeRotation Q (-u),rotation_inverse Q u,by simpa using rotation_inverse Q (-u)⟩
  let z := t • (Complex.I • A)
  have h := Matrix.exp_units_conj g z
  change exp (chargeRotation Q u*z*chargeRotation Q (-u)) = chargeRotation Q u*exp z*chargeRotation Q (-u) at h
  unfold twistAction
  change chargeRotation Q u*exp z*chargeRotation Q (-u) = _
  rw [←h]
  congr 1
  dsimp [z]; simp only [Matrix.mul_smul,Matrix.smul_mul]

/-- Product of exponentials with the perturbed and original finite SWAP Hamiltonians. -/
theorem countingCocycle_eq_exp (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (u t : ℝ) :
    countingCocycle q n u t = exp (t • (Complex.I • (HI d (2*n)+twistDifference q n u))) *
      exp ((-t) • (Complex.I • HI d (2*n))) := by
  unfold countingCocycle spinUnitary; rw [twistAction_exp]
  have h : HI d (2*n)+twistDifference q n u = twistAction (leftCharge q n) u (HI d (2*n)) := by
    unfold twistDifference; abel
  rw [h]

private lemma rotation_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℂ}
    (hQ : Q.IsHermitian) (u : ℝ) : chargeRotation Q u ∈ unitary (Matrix ι ι ℂ) := by
  rw [Unitary.mem_iff,Matrix.star_eq_conjTranspose,rotation_adjoint hQ,rotation_inverse]
  constructor
  · simpa using rotation_inverse Q (-u)
  · rfl

lemma countingCocycle_mem_unitary (hH : qᴴ=q) (n : ℕ) (u t : ℝ) :
    countingCocycle q n u t ∈ unitary (Matrix (Cfg d (2*n)) (Cfg d (2*n)) ℂ) := by
  have hA := leftCharge_hermitian hH n
  exact mul_mem (mul_mem (mul_mem (rotation_unitary hA u) (spinUnitary_mem_unitary t))
    (rotation_unitary hA (-u))) (spinUnitary_mem_unitary (-t))

lemma countingCocycle_zero (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (u : ℝ) :
    countingCocycle q n u 0=1 := by
  simp only [countingCocycle,neg_zero,spinUnitary_zero,twistAction,Matrix.mul_one,rotation_inverse]

/-- Right logarithmic derivative of the relative dynamics. -/
theorem countingCocycle_deriv (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (u s : ℝ) :
    HasDerivAt (countingCocycle q n u)
      (Complex.I • (countingCocycle q n u s * heisenberg s (twistDifference q n u))) s := by
  let H := HI d (2*n)
  let D := twistDifference q n u
  let E := fun t : ℝ => exp (t • (Complex.I • (H+D)))
  let V := spinUnitary d (2*n)
  have hp : HasDerivAt E (E s*(Complex.I • (H+D))) s := hasDerivAt_exp_smul_const _ s
  have h₀ : HasDerivAt V ((Complex.I • H)*V (-s)) (-s) := hasDerivAt_exp_smul_const' _ (-s)
  have hm : HasDerivAt (fun t => V (-t)) (-((Complex.I • H)*V (-s))) s := by
    apply (h₀.scomp s (hasDerivAt_neg' s)).congr_deriv; exact neg_one_smul ℝ _
  have hw : countingCocycle q n u = fun t => E t*V (-t) := funext (countingCocycle_eq_exp q n u)
  rw [hw]
  apply (hp.mul hm).congr_deriv
  have hv : V (-s)*V s = 1 := by dsimp [V]; rw [←spinUnitary_add,neg_add_cancel,spinUnitary_zero]
  change E s*(Complex.I • (H+D))*V (-s) + E s*(-((Complex.I • H)*V (-s))) =
    Complex.I • (E s*V (-s)*(V s*D*V (-s)))
  have hmul : E s*V (-s)*(V s*D*V (-s))=E s*(D*V (-s)) := by
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc (V (-s)) (V s),hv,Matrix.one_mul]
  rw [hmul]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_neg,Matrix.add_mul,Matrix.mul_add,smul_add,
    Matrix.mul_assoc,smul_neg,neg_add_cancel_left,add_neg_cancel_right]
  abel

/-- Exact full counting statistics for the two projective measurements with Schrödinger evolution. -/
theorem countingCocycle_charFun (hH : qᴴ = q) (n : ℕ) (u t : ℝ) :
    charFun (chargeLaw (leftCharge_hermitian hH n) (spinUnitary d (2*n) (-t))) u =
      trace (countingCocycle q n u t) / (d:ℂ)^(2*n) := by
  have hc : Fintype.card (Cfg d (2*n)) = d^(2*n) := by simp [Cfg]
  rw [chargeLaw_charFun,spinUnitary_adjoint,neg_neg,hc,Nat.cast_pow]
  simp only [countingCocycle,twistAction,chargeRotation,Complex.ofReal_neg,neg_mul]

end Kpz.Experiment

