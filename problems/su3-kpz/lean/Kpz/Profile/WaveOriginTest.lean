import Kpz.Profile.WaveOriginLaw
import Kpz.Profile.WaveEnergyRows

/-!
# The source term for tested strip means

On one set of full momentum measure the fundamental row starts at
minus the momentum. Its strip derivative, tested by any bounded
spectral observable, equals the expected Hamiltonian frequency
against the same test.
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

def Origin (k : ℝ) : Prop :=
  (∀ᵐ z ∂κ k, A.θ (k,z) (0,0) 0 = ((-k:ℝ):ℂ)) ∧
  ∀ Z : Jet.Test Ω, HasDerivAt (fun w : ℂ => ∫ z, (Z.z z:ℂ) * A.θ (k,z) (0,0) w ∂κ k)
    ((∫ z, Z.z z * J.ω (k,z) ∂κ k : ℝ) : ℂ) 0

theorem origin [IsMarkovKernel κ] (hJ : J.Physical) (hP : S.h = swapM) :
    ∀ᵐ k ∂brillouin, A.Origin k := by
  filter_upwards [A.origin_law hJ hP,A.row_energy hJ] with k ho he
  refine ⟨ho.mono fun _ h => h.1,fun Z => ?_⟩
  obtain ⟨_,hd⟩ := Angle.test_derivative (f := fun z => A.F (k,z) (0,0))
    (fun z => A.phase (0,0) (k,z)) (A.measurable_fibre k _) (he (0,0)) (by simp)
    (by have := Innovation.complexBound_nonneg Q; positivity)
    Z.measurable Z.bound 0 strip_zero
  rw [← integral_complex_ofReal]
  convert hd using 1
  · rfl
  apply integral_congr_ae
  filter_upwards [ho] with z hz
  have h : DifferentiableAt ℂ (A.θ (k,z) (0,0)) 0 :=
    ((A.phase (0,0) (k,z)).lift _ strip_zero).differentiableAt
  rw [Complex.ofReal_mul,← hz.2]
  exact (h.hasDerivAt.const_mul (Z.z z:ℂ)).deriv.symm

end Continuation
end JointRows
end Kpz.Profile.Cut
