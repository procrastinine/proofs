import Kpz.Experiment.Measurement
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! Basis-free variance and characteristic function for a measured Hermitian charge. -/
noncomputable section
open Matrix Finset MeasureTheory NormedSpace Unitary
open scoped Matrix.Norms.Operator ComplexConjugate
namespace Kpz.Experiment
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {A : Matrix ι ι ℂ}

def inChargeBasis (hA : A.IsHermitian) : Matrix ι ι ℂ ≃⋆ₐ[ℂ] (Matrix ι ι ℂ) :=
  conjStarAlgAut ℂ (Matrix ι ι ℂ) (star hA.eigenvectorUnitary)

lemma inChargeBasis_charge (hA : A.IsHermitian) :
    inChargeBasis hA A = diagonal (fun x => (hA.eigenvalues x : ℂ)) :=
  hA.conjStarAlgAut_star_eigenvectorUnitary

lemma inChargeBasis_trace (hA : A.IsHermitian) (B : Matrix ι ι ℂ) :
    trace (inChargeBasis hA B) = trace B := by
  rw [inChargeBasis,conjStarAlgAut_star_apply,Matrix.trace_mul_cycle]
  simp

def chargeLaw (hA : A.IsHermitian) (V : Matrix ι ι ℂ) : Measure ℝ :=
  twoLaw (inChargeBasis hA V) hA.eigenvalues

lemma chargeLaw_prob (hA : A.IsHermitian) {V : Matrix ι ι ℂ} (hl : Vᴴ*V=1) :
    IsProbabilityMeasure (chargeLaw hA V) := by
  apply twoLaw_prob
  change star (inChargeBasis hA V) * inChargeBasis hA V = 1
  rw [← map_star, ← map_mul, show star V * V = 1 from hl, map_one]

lemma chargeLaw_centered (hA : A.IsHermitian) {V : Matrix ι ι ℂ} (hl : Vᴴ*V=1) (hr : V*Vᴴ=1) :
    ∫ j, j ∂chargeLaw hA V = 0 := by
  apply twoLaw_centered
  · change star (inChargeBasis hA V) * inChargeBasis hA V = 1
    rw [← map_star, ← map_mul, show star V * V = 1 from hl, map_one]
  · change inChargeBasis hA V * star (inChargeBasis hA V) = 1
    rw [← map_star, ← map_mul, show V * star V = 1 from hr, map_one]

theorem chargeLaw_second (hA : A.IsHermitian) {V : Matrix ι ι ℂ} (hl : Vᴴ * V = 1) (hr : V * Vᴴ = 1) :
    let B := A - Vᴴ*A*V
    ∫ j, j^2 ∂chargeLaw hA V = (trace (Bᴴ*B)).re / Fintype.card ι := by
  let B := A-Vᴴ*A*V
  have hB : V*A-A*V = V*B := by simp [B,Matrix.mul_sub,← Matrix.mul_assoc,hr]
  have hnorm : (V*B)ᴴ*(V*B)=Bᴴ*B := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hl, one_mul]
  rw [chargeLaw, twoLaw_second]
  dsimp only
  rw [← inChargeBasis_charge, ← map_mul, ← map_mul, ← map_sub]
  change (trace (star (inChargeBasis hA (V*A-A*V))*inChargeBasis hA (V*A-A*V))).re / _ = _
  rw [← map_star, ← map_mul, inChargeBasis_trace, hB]
  exact congrArg (fun M : Matrix ι ι ℂ => (trace M).re / Fintype.card ι) hnorm

private lemma diagonal_charFun (V : Matrix ι ι ℂ) (Q : ι → ℝ) (u : ℝ) :
    charFun (twoLaw V Q) u =
      trace ((diagonal fun x => Complex.exp (u*Q x*Complex.I)) * Vᴴ *
        (diagonal fun x => Complex.exp (-(u*Q x*Complex.I))) * V) / Fintype.card ι := by
  rw [charFun_apply_real,integral_twoLaw,Matrix.trace,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  rw [Matrix.diag_apply,Matrix.mul_apply,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro y _
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.conjTranspose_apply]
  have E : ((u : ℂ) * (Q x-Q y) * Complex.I) =
      (u*Q x*Complex.I) + (-(u*Q y*Complex.I)) := by ring
  rw [Complex.ofReal_sub, E, Complex.exp_add]
  simp only [twoWeight, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.normSq_eq_conj_mul_self,starRingEnd_apply]
  ring

private lemma inChargeBasis_exp (hA : A.IsHermitian) (z : ℂ) :
    inChargeBasis hA (exp (z • A)) =
      diagonal (fun x => Complex.exp (z * hA.eigenvalues x)) := by
  calc _ = exp (inChargeBasis hA (z • A)) := NormedSpace.map_exp (inChargeBasis hA) (inChargeBasis hA).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional _
       _ = _ := ?_
  rw [map_smul, inChargeBasis_charge, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  apply congrArg diagonal
  funext x
  rw [Pi.exp_def]
  simp [Complex.exp_eq_exp_ℂ]

/-- Exact finite tracial twist formula for the two projective measurements. -/
theorem chargeLaw_charFun (hA : A.IsHermitian) (V : Matrix ι ι ℂ) (u : ℝ) :
    charFun (chargeLaw hA V) u =
      trace (exp (((u : ℂ)*Complex.I) • A) * Vᴴ * exp ((-((u : ℂ)*Complex.I)) • A) * V)
       / Fintype.card ι := by
  let P := inChargeBasis hA
  let z : ℂ := (u:ℂ)*Complex.I
  have hp : P (exp (z • A)) = diagonal (fun x => Complex.exp (u*hA.eigenvalues x*Complex.I)) := by
    refine (inChargeBasis_exp hA _).trans ?_
    apply congrArg diagonal
    funext x
    apply congrArg Complex.exp
    dsimp [z]
    ring
  have hm : P (exp ((-z) • A)) = diagonal (fun x => Complex.exp (-(u*hA.eigenvalues x*Complex.I))) := by
    rw [inChargeBasis_exp]
    congr 1
    funext x
    congr 1
    dsimp [z]
    ring
  have hs : P Vᴴ = (P V)ᴴ := map_star P V
  refine (diagonal_charFun (inChargeBasis hA V) hA.eigenvalues u).trans ?_
  apply congrArg (fun v : ℂ => v / (Fintype.card ι : ℂ))
  calc _ = trace (P (exp (z • A) * Vᴴ * exp ((-z) • A) * V)) := by
             rw [map_mul,map_mul,map_mul,hp,hm,hs]
       _ = _ := inChargeBasis_trace hA _
end Kpz.Experiment
