import Kpz.ThermalTransport.Cut

/-!
# Thermal transport laws from the current estimates

The powers in un:eq:laws are limits of logarithmic quotients. The
hypotheses distinguish regularity of the equilibrium state, conservation
and the two estimates in un:eq:arcs. All arguments are for a fixed
temperature and require no uniformity as the temperature approaches zero.
-/

noncomputable section

open Filter Real
open scoped Topology

namespace Kpz.ThermalTransport

variable {X : Spectrum} {Y : Correlation}

/-- The variance of the integrated current grows with exponent $2/3$. -/
theorem Dynamics.transfer_log_limit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (D : Dynamics Y H)
    (hf : Y.HasTransform X.S) (hA : Arcs X.currentMass) :
    Tendsto (fun t => log (‖D.transfer t‖^2) / log t) atTop (𝓝 (2/3)) := by
  have hc : Tendsto (fun t : ℝ => log Y.χ / log t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h := hc.add (Y.spatial_log_limit hf hA one_pos (by norm_num))
  rw [zero_add,mul_one] at h
  obtain ⟨c,hc',hl⟩ := Y.spatial_lower hf hA.lower one_pos (by norm_num) one_pos
  apply h.congr'
  filter_upwards [hl, eventually_gt_atTop (0:ℝ)] with t ht ht'
  have hm : 0 < Y.moment 1 t := lt_of_lt_of_le (by positivity) ht
  rw [D.cut_identity hf,Real.log_mul Y.χ_pos.ne' hm.ne',add_div]

/-- The exponents of the spatial moments, low-frequency current, spin
frequency moments and transfer variance, in that order. -/
structure Laws (X : Spectrum) (Y : Correlation) : Prop where
  spatial : ∀ p : ℝ, 0 < p → p ≤ 2 →
    Tendsto (fun t => log (Y.moment p t) / log t) atTop (𝓝 (2*p/3))
  current : Tendsto (fun w => log (X.currentMass 0 w) / log w)
    (𝓝[>] (0:ℝ)) (𝓝 (2/3))
  frequency : ∀ p : ℝ, 0 < p →
    Tendsto (fun k => log (Transport.freqMoment (X.S k) p) / log |k|)
      (𝓝[≠] (0:ℝ)) (𝓝 (min (3*p/2) 2))
  transfer : ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : Dynamics Y H), Tendsto (fun t => log (‖D.transfer t‖^2) / log t) atTop (𝓝 (2/3))

/-- All the powers in un:eq:laws from the two current bounds of un:eq:arcs. -/
theorem laws (hf : Y.HasTransform X.S) (hA : Arcs X.currentMass) : Laws X Y where
  spatial := fun _ hp hp' => Y.spatial_log_limit hf hA hp hp'
  current := hA.current_log_limit
  frequency := fun _ hp => X.frequency_log_limit hA hp
  transfer := fun D => D.transfer_log_limit hf hA

end Kpz.ThermalTransport
