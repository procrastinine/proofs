import Kpz.Transport.BondConcentration
import Kpz.Transport.BondSpectralMeasure
import Kpz.Transport.ChargeIndependence
import Kpz.Transport.CurrentSign
import Kpz.Transport.Limsup
import Kpz.Transport.LogAverage
import Kpz.Transport.MomentsCurrentTails
import Kpz.Transport.MomentsStatements
import Kpz.Transport.MomentsRigidity
import Kpz.Transport.MomentumCharge
import Kpz.Transport.MomentumClockConsequences
import Kpz.Transport.MomentumClockLog
import Kpz.Transport.MomentumImprovedTime
import Kpz.Transport.MomentumFiber
import Kpz.Transport.MomentumFiberContinuity
import Kpz.Transport.MomentumRays
import Kpz.Transport.MomentumSharp
import Kpz.Transport.TruncatedGrowth

/-! Transport exponents for the infinite fundamental permutation chain at infinite temperature. -/
noncomputable section
open Real Filter Matrix MeasureTheory
open scoped Topology
namespace Kpz.Main

open Kpz.Rows Kpz.Setting
open Kpz.Transport
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- The second moment divided by time diverges. -/
theorem infinite_diffusion (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) :
    Tendsto (fun t : ℝ => (∑' x : ℤ, (x:ℝ)^2 * ct q t x)/t) atTop atTop := by
  obtain ⟨c,T,hc,H⟩ := superlinear hd
  apply tendsto_atTop_mono' (f₁ := fun t : ℝ => c*log t) _ _ (tendsto_log_atTop.const_mul_atTop hc)
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop T] with t hp hT
  rw [le_div_iff₀ hp]
  simpa only [abs_of_pos hp, mul_right_comm c] using H q hH h0 ht t (by simpa [abs_of_pos hp] using hT)

/-- Joint statement of the spatial, bond-current and frequency exponents.
The second spatial moment is included at p = 2. -/
theorem transport_exponents (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) :
    (∀ p : ℝ, 0 < p → p ≤ 2 →
      Tendsto (fun t : ℝ => log (∑' x : ℤ, |(x:ℝ)|^p * ct q t x)/log t) atTop (𝓝 (2*p/3))) ∧
    Tendsto (fun t : ℝ => log (‖∫ u in (0:ℝ)..t, U u (xv q)‖^2)/log t) atTop (𝓝 ((2:ℝ)/3)) ∧
    (∀ p : ℝ, 0 < p → Tendsto (fun k : ℝ => log (∫ w : ℝ, |w|^p ∂Sk q k) / log |k|)
        (𝓝[≠] 0) (𝓝 (min (3*p/2) 2))) := by
  refine ⟨?_, bond_variance_log_limit hd hH h0 ht, fun _ hp => frequency_moment_log_limit hd hH h0 ht hp⟩
  intro p hp hp2
  rcases lt_or_eq_of_le hp2 with h | rfl
  · exact spatial_moment_log_limit hd hH h0 ht hp h
  · simpa only [Real.rpow_two,sq_abs,show (2:ℝ)*2/3=4/3 by ring] using second_moment_log_limit hd hH h0 ht

/-- Every dimension d ≥ 2 has a concrete Hermitian traceless charge realizing the second-moment exponent. -/
theorem exists_charge_with_transport_exponent (d : ℕ) (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    ∃ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q ∧ q ≠ 0 ∧ trace q = 0 ∧
      Tendsto (fun t : ℝ => log (∑' x : ℤ, (x:ℝ)^2 * ct q t x)/log t) atTop (𝓝 ((4:ℝ)/3)) := by
  letI : NeZero d := ⟨by omega⟩
  let a : Fin d := ⟨0, by omega⟩
  let b : Fin d := ⟨1, by omega⟩
  let q := Kpz.Lax.eu a a - Kpz.Lax.eu b b
  have e : a ≠ b := by simp [a,b]
  have hH : qᴴ = q := by simp [q,conjTranspose_sub,Kpz.Lax.conjTranspose_eu]
  have h0 : q ≠ 0 := by
    intro h
    have eq := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M a a) h
    simpa [q, Kpz.Lax.eu_apply, e.symm] using eq
  have ht : trace q = 0 := by simp [q, Kpz.Lax.eu, trace_sub, Matrix.trace_single_eq_same]
  exact ⟨q,hH,h0,ht,second_moment_log_limit hd hH h0 ht⟩

end Kpz.Main
