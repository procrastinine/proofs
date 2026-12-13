module

public import Quench.Thermal.TransferPacket

/-!
# Limits of angular tests at a fixed spatial separation

The angular packet suppresses large integer frequencies. The variation
bound permits evaluation at the moving lattice point immediately to the
left of any fixed positive separation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped Real ContDiff

namespace Quench.Thermal

variable {ν : ℕ → Measure Lab} {σ : ℕ → ℝ → FiniteMeasure ℝ}
    {N : ℕ → ℝ} {A c b r : ℝ} {ρ : ℕ → Measure Transfer} {τ : Measure Transfer}
    {g : ℝ → ℝ}

theorem Expansion.probe_error (e : Expansion ν ρ N) (h : Chain ν σ N A c b)
    (hr : 0 < r) (hs : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) :
    Tendsto (fun i => (∫ p, transferProbe (sitePoint (N i) r) g p ∂ρ i) -
      ∫ p, transferProbe r g p ∂ρ i) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := packet_linear hs hk
  have hm := sitePoint_tendsto h.diverges r
  let K := 1+(-(r/4)- -(r/2))⁻¹
  let M := A * (min 1 (r/4)) ^ (-b)
  have hp : 0 < K := by
    have : 0 < -(r/4)- -(r/2) := by linarith
    unfold K
    positivity
  have ht : Tendsto (fun i => C*((r-sitePoint (N i) r)*K)*M) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds.sub hm (a := r)).mul_const K).const_mul C).mul_const M
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [e.eventually_heat h (show 0 < r/4 by positivity),
    hm.eventually (lt_mem_nhds (half_lt_self hr))] with i hi hu
  have hx : r/4 ≤ sitePoint (N i) r := by linarith
  have hy := sitePoint_le (h.pos i) r
  have hz := sub_nonneg.mpr hy
  rw [← integral_sub (transferProbe_integrable (transferHeat_integrable hx hi.1) hs hk)
    (transferProbe_integrable (transferHeat_integrable (hx.trans hy) hi.1) hs hk)]
  refine (norm_integral_le_of_norm_le (hi.1.const_mul (C*((r-sitePoint (N i) r)*K)))
    (ae_of_all _ fun p => transferProbe_error hr hu.le hy hb p)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hi.2 (by positivity)

theorem Expansion.packet_limit (e : Expansion ν ρ N) (h : Chain ν σ N A c b)
    [IsFiniteMeasureOnCompacts τ] (hl : CompactLimit ρ atTop τ) (hr : 0 < r)
    (hs : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) :
    Tendsto (fun i => testedTransfer (ρ i) (sitePoint (N i) r) g) atTop
      (𝓝 (testedTransfer τ r g)) := by
  have hh := (e.limit_growth h hl).integrable _ hr
  have ht := hl.attenuated 0 (transferHeat_positive (r/2))
    (e.eventually_heat h (half_pos hr)) (transferProbe_controlled (half_lt_self hr) hs hk)
  have hu := (e.probe_error h hr hs hk).add ht
  simp only [sub_add_cancel,zero_add] at hu
  rw [testedTransfer_eq hh hs.continuous hk]
  refine hu.congr' ?_
  filter_upwards [e.eventually_heat h (half_pos hr),
    (sitePoint_tendsto h.diverges r).eventually (lt_mem_nhds (half_lt_self hr))] with i hi hv
  have _ := e.compacts h i
  exact (testedTransfer_eq (transferHeat_integrable hv.le hi.1) hs.continuous hk).symm

theorem Expansion.angle_limit (e : Expansion ν ρ N) (h : Chain ν σ N A c b)
    [IsFiniteMeasureOnCompacts τ] (hl : CompactLimit ρ atTop τ) (hr : 0 < r)
    (hs : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) (hu : tsupport g ⊆ Ioo 0 (2*π)) :
    Tendsto (fun i => ∫ θ : ℝ, midpoint (ν i) (sitePoint (N i) r) θ * (g θ:ℂ)) atTop
      (𝓝 (testedTransfer τ r g)) := by
  refine (e.packet_limit h hl hr hs hk).congr' ?_
  filter_upwards [h.diverges.eventually (eventually_ge_atTop (1/r))] with i hi
  have hj : 0 < site (N i) r := Int.floor_pos.mpr (by rw [mul_comm];exact (div_le_iff₀ hr).mp hi)
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  by_cases hg : g θ = 0
  · simp [hg]
  have ht := hu (subset_closure hg)
  simp only [(h.reflection i).real]
  exact congrArg (· * (g θ:ℂ)) (e.represents i _ hj θ ⟨ht.1.le,ht.2.le⟩)

end Quench.Thermal
end
