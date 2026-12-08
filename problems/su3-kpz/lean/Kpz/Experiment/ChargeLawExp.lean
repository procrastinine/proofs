import Kpz.Experiment.MeasurementSpectrum

/-!
# The generating function of the two-measurement law for complex arguments

`chargeLaw_cexp` is the first formula of lem:twomeas-limit (i) for every
complex counting field: `E e^{zJ} = τ(e^{zQ} V^* e^{-zQ} V)`; `z = iλ` in the manuscript's notation.
-/
noncomputable section
open Matrix Finset MeasureTheory NormedSpace
open scoped Matrix.Norms.Operator ComplexConjugate
namespace Kpz.Experiment
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem twoLaw_cexp (V : Matrix ι ι ℂ) (Q : ι → ℝ) (z : ℂ) :
    ∫ j : ℝ, Complex.exp (z * j) ∂twoLaw V Q =
      trace ((diagonal fun x => Complex.exp (z * Q x)) * Vᴴ *
        (diagonal fun x => Complex.exp (-(z * Q x))) * V) / Fintype.card ι := by
  rw [integral_twoLaw, Matrix.trace, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro y _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply]
  have E : z * ((Q x - Q y : ℝ) : ℂ) = z * Q x + -(z * Q y) := by push_cast; ring
  rw [E, Complex.exp_add]
  simp only [twoWeight, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
  ring

private lemma inChargeBasis_expC {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (z : ℂ) :
    inChargeBasis hA (exp (z • A)) = diagonal (fun x => Complex.exp (z * hA.eigenvalues x)) := by
  calc _ = exp (inChargeBasis hA (z • A)) := NormedSpace.map_exp (inChargeBasis hA)
            (inChargeBasis hA).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional _
       _ = _ := ?_
  rw [map_smul, inChargeBasis_charge, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  apply congrArg diagonal
  funext x
  rw [Pi.exp_def]
  simp [Complex.exp_eq_exp_ℂ]

/-- **lem:twomeas-limit (i), first formula**: for every complex `z`,
`E e^{zJ} = τ(e^{zQ} V^* e^{-zQ} V)`, where `J` is the two-measurement transfer of the Hermitian
charge `Q` under the evolution `V` in the tracial state. -/
theorem chargeLaw_cexp {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (V : Matrix ι ι ℂ) (z : ℂ) :
    ∫ j : ℝ, Complex.exp (z * j) ∂chargeLaw hA V =
      trace (exp (z • A) * Vᴴ * exp ((-z) • A) * V) / Fintype.card ι := by
  let P := inChargeBasis hA
  have hp : P (exp (z • A)) = diagonal (fun x => Complex.exp (z * hA.eigenvalues x)) :=
    inChargeBasis_expC hA z
  have hm : P (exp ((-z) • A)) = diagonal (fun x => Complex.exp (-(z * hA.eigenvalues x))) := by
    rw [inChargeBasis_expC]
    congr 1; funext x; congr 1; ring
  have hs : P Vᴴ = (P V)ᴴ := map_star P V
  refine (twoLaw_cexp (inChargeBasis hA V) hA.eigenvalues z).trans ?_
  apply congrArg (fun v : ℂ => v / (Fintype.card ι : ℂ))
  calc _ = trace (P (exp (z • A) * Vᴴ * exp ((-z) • A) * V)) := by
             rw [map_mul, map_mul, map_mul, hp, hm, hs]
       _ = _ := inChargeBasis_trace hA _

end Kpz.Experiment
