import Kpz.Profile.WaveFirstErrors
import Kpz.Profile.JetDeficit

/-!
# An explicit test of the discrete harmonic equation
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut.JointRows.Continuation

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}

open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}

variable {J : JointRows hS q Q κ} {A : J.Continuation}

variable [IsMarkovKernel κ]

open Jet


variable {k t C N : ℝ} {i : RowIndex d} 

/-- It suffices to test the smearing error with one common coefficient
for all rapidities. The remaining errors are controlled pointwise. -/
theorem Regular.explicit_defect (h : A.Regular k)
    (hN : 10^8 ≤ N) (hk : 1/(4*N^3) ≤ Dk k) (hC : 10^15 ≤ C)
    (x : ℝ) (Z : Jet.Test Ω) (ht : t = 1-(N⁻¹)^400)
    (hsm : ∀ (Y : Ω → ℂ), Measurable Y → (∀ z, ‖Y z‖ ≤ 1) →
      let g := fun u => Strip.density 0 t (u-x) *
        (∫ z, (Y z * (A.pairPhase (k,z) i u t - A.fused (k,z) i u)).im ∂κ k)
      Integrable g ∧ |∫ u, g u| ≤ 10^12*(1+x^2)*((N⁻¹)^12+Dk k^2))
    (hch : ∀ u : ℝ, let φ := fun z => A.angle (k,z) i x;
      |Strip.sides (A.affineTest k i Z φ) t u - (A.realRows.response k Z).outward i.1 i.2 u -
        A.discrepancy k i Z φ t u| ≤
        C*d*Dk k^2*((i.2:ℝ)+1+|x|)^2*(1+|u-x|)^4) :
    |(A.realRows.response k Z).defect i.1 i.2 x| ≤
      15*C*d*Dk k^2*((i.2:ℝ)+1+|x|)^2 := by
  let φ := fun z => A.angle (k,z) i x
  have hφ := A.measurable_angle k i x
  have h₀ := Strip.smearing_height hN
  rw [← ht] at h₀
  have ht₀ : 0 < t := by linarith only [h₀.1]
  obtain ⟨_,hf⟩ := h.affine Z hφ ht₀ h₀.2 i
  obtain ⟨hz,he⟩ := hsm (pairTest Z φ) (pairTest_measurable Z hφ) (pairTest_bound Z φ)
  have hc : 0 < C := by linarith
  have hh := Strip.compare_integrals (x := x) 0 (Strip.value_weight h₀.1 h₀.2.le)
    (Strip.value_distance h₀.1 h₀.2.le) hf.sides_cont (A.realRows.response k Z) i
    (r := A.discrepancy k i Z φ t) hz he (K := C*d*Dk k^2*((i.2:ℝ)+1+|x|)^2)
    (by positivity) hch
  rw [h.at_angle Z ht₀ h₀.2 i x,ht] at hh
  have hd : (2:ℝ) ≤ d := by exact_mod_cast S.two_le
  simpa only [initial,ite_true,strip_symm _ x,Response.defect,Jet.extend] using
    hh.trans (Strip.boundary_price hd hN hk (by simp) hC x)

end Kpz.Profile.Cut.JointRows.Continuation
