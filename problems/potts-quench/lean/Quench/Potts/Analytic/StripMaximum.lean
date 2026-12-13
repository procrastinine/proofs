module

public import Quench.Potts.Analytic.StripMap
public import Mathlib.Analysis.Complex.PhragmenLindelof

/-!
# A strip maximum principle for bounded tails

The target space may be a matrix algebra with its operator norm.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Inversion

open Real Set

theorem strip_max {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {c : ℝ}
    (hd : DifferentiableOn ℂ f strip)
    (hB : ∃ M : ℝ, ∀ z ∈ strip, 1 ≤ π/2 * |z.im| → ‖f z‖ ≤ M)
    (ha : ∀ z : ℂ, z.re = -(1/2) → ‖f z‖ ≤ c)
    (hb : ∀ z : ℂ, z.re = 1/2 → ‖f z‖ ≤ c)
    {z : ℂ} (hz : z ∈ strip) : ‖f z‖ ≤ c := by
  obtain ⟨h₁,h₂⟩ := strip_mem.mp hz
  refine PhragmenLindelof.vertical_strip ?_ ?_ ha hb h₁ h₂
  · refine (hd.mono (closure_minimal ?_ ?_)).diffContOnCl
    · exact fun _ hx => strip_mem.mpr ⟨hx.1.le,hx.2.le⟩
    · exact isClosed_le Complex.continuous_re.abs continuous_const
  · obtain ⟨M,hM⟩ := hB
    refine ⟨0, div_pos pi_pos (by norm_num), 0, Asymptotics.IsBigO.of_bound M ?_⟩
    rw [eventually_inf_principal, eventually_comap]
    filter_upwards [eventually_ge_atTop (1/(π/2))] with y hy w hw hw'
    have hp : w ∈ strip := strip_mem.mpr ⟨hw'.1.le,hw'.2.le⟩
    have hk : 1 ≤ π/2 * |w.im| := by
      rw [mul_comm, ← div_le_iff₀ (by positivity)]
      exact hy.trans_eq hw.symm
    simpa using hM w hp hk

end Quench.Potts.Inversion
end
