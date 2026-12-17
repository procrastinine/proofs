import Kpz.ThermalPressure.RationalTransport
import Kpz.ThermalPressure.HierarchyGradient
import Kpz.ThermalTransport.Frequency

/-!
# Absolute spin velocity in the Gibbs state of a hierarchy flow
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.LaxFamily Kpz.Yangian
open Kpz.Setting Kpz.ThermalTransport Kpz.ThermalCurrent Kpz.ThermalHierarchy
open Kpz.Rows Kpz.Rows.Finite Kpz.ThermalState
open scoped Kronecker ComplexConjugate

open Real MeasureTheory

namespace Kpz.ThermalTransport.Spectrum

/-- The upper current estimate alone excludes a nonzero limiting velocity, including
at any zero of the Yangian overlap. Here we keep the unsymmetrized measure. -/
theorem zero_velocity (X : Spectrum) (h : UpperArc X.currentMass) :
    Tendsto (fun k => ∫ ω : ℝ, |ω / (-k)| ∂X.S k) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := X.spin_low_upper h (p:=1) one_pos (by norm_num) (1/4) (by norm_num)
  have he : (1/4:ℝ) > 0 := by norm_num
  have ht := ((Real.continuous_rpow_const he.le).tendsto 0).comp
    (tendsto_abs_nhdsNE_zero.mono_right nhdsWithin_le_nhds)
  have ht' : Tendsto (fun k : ℝ => C * |k|^(1/4:ℝ)) (𝓝[≠] 0) (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow he.ne'] using ht.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ht' (Eventually.of_forall fun k => integral_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [hC, tendsto_abs_nhdsNE_zero.eventually self_mem_nhdsWithin] with k hk hk'
  have hk0 : 0 < |k| := hk'
  simp only [abs_div, abs_neg, integral_div]
  rw [div_le_iff₀ hk0, mul_assoc, ← Real.rpow_add_one hk0.ne']
  simpa only [Transport.freqMoment, Real.rpow_one,
    show (3 * 1 / 2 - 1 / 4:ℝ) = 1 / 4 + 1 by norm_num] using hk

end Kpz.ThermalTransport.Spectrum

namespace Kpz.Yangian.RationalSquare

open RootConstruction Periodic Cells

variable {N d m n : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {v : Fin N → ℝ} {c : Flows}

/-- An arbitrary finite linear combination of rational transfer charges has zero
spin velocity in its own equilibrium state, in first absolute mean. -/
theorem hierarchy_velocity [NeZero m] (hc : width c + 1 ≤ m) (v : Fin N → ℝ)
    (β : ℝ) (hv : V.act v ≠ 0) :
    Tendsto (fun k => ∫ ω : ℝ, |ω / (-k)| ∂(Q.physicalCharge hc v β hv).spectrum.S k)
      (𝓝[≠] (0:ℝ)) (𝓝 0) :=
  by
    obtain ⟨hu,_⟩ := Q.hierarchy_estimates
    exact Spectrum.zero_velocity _ (hu.upper hc v β hv)

end Kpz.Yangian.RationalSquare
