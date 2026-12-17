import Kpz.ThermalRegister.CutCenterSeries

/-!
# Averaging a local matrix over imaginary time

For a commutator eigenvalue w the multiplier is the mean of
exp(−a β w) for 0 ≤ a ≤ 1. In particular it fixes every observable
that commutes with the Hamiltonian.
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

open MeasureTheory
open scoped Interval

variable (H : Matrix α α ℂ) (β : ℝ) (X : Matrix α α ℂ)

lemma imag_continuous : Continuous (fun a : ℝ => imaginary H (-(a*β)) X) :=
  (continuous_imaginary H X).comp (continuous_id.mul continuous_const).neg

def imagAverage : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ where
  toFun X := ∫ a in (0:ℝ)..1, imaginary H (-(a*β)) X
  map_add' X Y := by
    simp only [imaginary,Matrix.mul_add,Matrix.add_mul]
    exact intervalIntegral.integral_add ((imag_continuous H β X).intervalIntegrable _ _)
      ((imag_continuous H β Y).intervalIntegrable _ _)
  map_smul' c X := by
    simp only [imaginary_smul,RingHom.id_apply]
    exact intervalIntegral.integral_smul _ _

lemma imagAverage_apply :
    imagAverage H β X = ∫ a in (0:ℝ)..1, imaginary H (-(a*β)) X := rfl

lemma imagAverage_map {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : Matrix α α ℂ →ₗ[ℂ] E) :
    f (imagAverage H β X) = ∫ a in (0:ℝ)..1, f (imaginary H (-(a*β)) X) :=
  (f.toContinuousLinearMap.intervalIntegral_comp_comm
    ((imag_continuous H β X).intervalIntegrable _ _)).symm

lemma imagAverage_zero : imagAverage H 0 X = X := by
  simp [imagAverage_apply]

lemma imaginary_hom (f : Matrix α α ℂ →ₐ[ℂ] Matrix γ γ ℂ) (t : ℝ) :
    f (imaginary H t X) = imaginary (f H) t (f X) := by
  rw [imaginary,map_mul,map_mul,← weight_hom,← weight_hom,imaginary]

end Auxiliary

namespace Auxiliary

lemma imagAverage_hom (f : Matrix α α ℂ →ₐ[ℂ] Matrix γ γ ℂ)
    (H : Matrix α α ℂ) (β : ℝ) (X : Matrix α α ℂ) :
    f (imagAverage H β X) = imagAverage (f H) β (f X) := by
  change f.toLinearMap (imagAverage _ _ _) = _
  rw [imagAverage_map,imagAverage_apply]
  exact intervalIntegral.integral_congr fun t _ => imaginary_hom _ _ f _

end Auxiliary

namespace Train

variable [NeZero d] {η : Bond d} (T : Train η R)

abbrev imagAverage (β : ℝ) (n : ℕ) : Joint α d (edges n+1) →ₗ[ℂ] Joint α d (edges n+1) :=
  Auxiliary.imagAverage (T.centre n) β

end Train
end Kpz.ThermalTransport
