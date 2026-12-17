import Kpz.ThermalState.CutLimit
import Kpz.ThermalState.CutPair

/-!
# The static sum rule for a rational bond

Rotational invariance identifies the finite cut commutator with the
spin product on its two sides. The thermal derivative of the same
commutator was already evaluated by summing currents in the interior.
Comparing the two limits gives the weighted first spatial moment of the
spin correlation, in every direction.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.Frobenius Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} [NeZero d] {η : Bond d} {h : Two d} {σ : ℝ}

variable {v y : Fin N → ℝ} {C : ℝ → ℤ → ℝ}

/-- The thermodynamic limit of the static product across a cut. -/
theorem tendsto_static_crossing (he : η.h = toCfg h) (hi : Invariant V h)
    (hy : y ≠ 0) (ht : Test V h σ (V.act y)) (v : Fin N → ℝ) (β : ℝ)
    (hstat : ∀ T : ℝ, ∃ K ρ, LocalEstimates V η v C T K ρ) :
    Tendsto (finiteCrossing η (V.act v) β) atTop
      (𝓝 (((-σ / G.Cadj * ∫ t in (0:ℝ)..β, spatialSum C t):ℝ):ℂ)) := by
  have htend := tendsto_chain_crossing he hi hy ht v β hstat
  have hfinite (n : ℕ) :
      gibbs (chainH η n) β (spinDeriv (chainQ (V.act v) n) (chainY V v n)) =
      -(G.Cadj:ℂ) * finiteCrossing η (V.act v) β n :=
    crossing_static 0 β (cut n) he hi v
  simp only [hfinite] at htend
  have hne : (G.Cadj:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.Cadj_pos.ne'
  have hi' : β * meanSusceptibility (spatialSum C) β =
      ∫ t in (0:ℝ)..β, spatialSum C t := by
    rw [meanSusceptibility, ← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_right,
      zero_mul, one_mul]
  have heq : ((-σ / G.Cadj * (∫ t in (0:ℝ)..β, spatialSum C t):ℝ):ℂ) =
      (-(G.Cadj:ℂ))⁻¹ * ((β:ℂ) * ((σ:ℂ) * meanSusceptibility (spatialSum C) β)) := by
    rw [← hi', Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_mul,
      inv_neg, div_eq_mul_inv]
    ring
  rw [heq]
  simpa only [← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr hne), one_mul] using
    htend.const_mul (-(G.Cadj:ℂ))⁻¹

/-- The positive-separation first moment sum rule, with the normalization
fixed by the two-site test. For the standard rational bond `σ = 2`. -/
theorem crossingMoment_eq (he : η.h = toCfg h) (hi : Invariant V h)
    (hy : y ≠ 0) (ht : Test V h σ (V.act y)) (v : Fin N → ℝ) (β : ℝ)
    (hstat : ∀ T : ℝ, ∃ K ρ, LocalEstimates V η v C T K ρ)
    {B r : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r) (hr' : r < 1)
    (hdecay : ∀ n, ∀ i ∈ Iio (cut n), ∀ j ∈ Ici (cut n),
      ‖gibbs (chainH η n) β (spin V v i * spin V v j)‖ ≤ B * r ^ (offset i j).natAbs) :
    crossingMoment C β = -σ / G.Cadj * ∫ t in (0:ℝ)..β, spatialSum C t := by
  obtain ⟨K,ρ,E⟩ := hstat |β|
  exact Complex.ofReal_injective <| tendsto_nhds_unique
    (E.tendsto_finiteCrossing le_rfl hB hr hr' hdecay)
    (tendsto_static_crossing he hi hy ht v β hstat)

end Kpz.ThermalState
