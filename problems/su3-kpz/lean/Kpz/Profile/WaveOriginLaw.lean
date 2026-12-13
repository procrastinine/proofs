import Kpz.Profile.WaveOriginAngle
import Kpz.Profile.WaveOriginComparison

/-!
# Momentum and Hamiltonian frequency on the charge spectrum

The values at zero are interpreted on the principal logarithmic
branch. Endpoints of the chosen momentum interval have measure zero.
The derivative holds pointwise on a common set of full charge measure.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}


namespace JointRows
namespace Continuation

variable {J : JointRows hS q Q κ} (A : J.Continuation)


variable [NeZero (d-1)]

lemma origin_jet (hJ : J.Physical) (hP : S.h = swapM) :
    ∀ᵐ p ∂brillouin ⊗ₘ κ, Origin.phaseError (A.F p (0,0)) p.1 (J.ω p) 0 = 0 ∧
      Origin.phaseErrorSlope (A.F p (0,0)) p.1 (J.ω p) = 0 := by
  obtain ⟨h₀,hd⟩ := J.sourceDifference_zero hP
  exact Origin.vanishing h₀ hd (A.sourceDifference_value hJ)
    (fun p => Origin.phaseError_derivative (A.phase (0,0) p) _ _)

theorem origin_law [IsMarkovKernel κ] (hJ : J.Physical) (hP : S.h = swapM) :
    ∀ᵐ k ∂brillouin, ∀ᵐ z ∂κ k, A.θ (k,z) (0,0) 0 = ((-k:ℝ):ℂ) ∧
      deriv (A.θ (k,z) (0,0)) 0 = (J.ω (k,z):ℂ) := by
  have hk : ∀ᵐ k ∂brillouin, |k| < π := by
    unfold brillouin
    apply Measure.ae_smul_measure
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (show ∀ᵐ k : ℝ, k ≠ π by rw [ae_iff]; simp)] with k h h'
    exact abs_lt.mpr ⟨h.1,h.2.lt_of_ne h'⟩
  filter_upwards [hk,Measure.ae_ae_of_ae_compProd (A.origin_jet hJ hP)] with k h hb
  filter_upwards [hb] with z hz
  exact Origin.phase_origin (f := A.F (k,z) (0,0)) h hz.1 hz.2

end Continuation
end JointRows
end Kpz.Profile.Cut
