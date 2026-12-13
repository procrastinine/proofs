module

public import Quench.Kubo.WaveSlice

/-!
# A variable momentum step and a growing Brillouin interval
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Real
open scoped Classical

variable {n : ℕ} {p : ℝ} {k : ℤ}

open MeasureTheory

variable {Q ε : ℝ} {F : ℤ → ℝ}

variable {L : ℕ → ℕ} {s K : ℕ → ℝ} {κ N a : ℝ}

theorem slice_measurable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
    (β t r : ℝ) (f : C → ℝ) (n : ℕ) (Q A : ℝ) :
    Measurable (slice β t r f n Q A) := by
  let G (k : ℤ) := if Spatial.included n k then weightedMode β t r f n Q A k else 0
  exact (show Measurable G from Measurable.of_discrete).comp (site_measurable Q)

theorem step_tendsto (hs : Tendsto s atTop atTop) (hk : Tendsto K atTop (𝓝 κ)) :
    Tendsto (fun i => sitePoint (s i) (K i)) atTop (𝓝 κ) := by
  have hl := hk.sub hs.inv_tendsto_atTop
  rw [sub_zero] at hl
  have hp := hs.eventually (eventually_gt_atTop 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hk
    (hp.mono fun i hi => by rw [Pi.inv_apply]; linarith [lt_sitePoint hi (K i)])
    (hp.mono fun i hi => sitePoint_le hi (K i))

theorem included_step (hn : 0 < n) (hN : 0 < N)
    (h : 2*|sitePoint (n/N) a| < N) : Spatial.included n (site (n/N) a) := by
  have hq : 0 < (n:ℝ)/N := by positivity
  rw [sitePoint,abs_div,abs_of_pos hq,← mul_div_assoc,div_lt_iff₀ hq,
    mul_comm N,div_mul_cancel₀ _ hN.ne',← Int.cast_abs,← Int.natCast_natAbs] at h
  exact Spatial.included_of_abs (by exact_mod_cast h)

theorem eventually_included
    (hs : Tendsto s atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/s i) atTop atTop)
    (hk : Tendsto K atTop (𝓝 κ)) :
    ∀ᶠ i in atTop, Spatial.included (L i) (site (L i/s i) (K i)) := by
  have h := (step_tendsto hl hk).abs.const_mul 2
  filter_upwards [hs.eventually (eventually_gt_atTop 0),hl.eventually (eventually_gt_atTop 0),
    h.eventually (gt_mem_nhds (show 2*|κ| < 2*|κ|+1 by linarith)),
    hs.eventually (eventually_ge_atTop (2*|κ|+1))] with i hi h₁ h₂ h₃
  have hn := Nat.cast_pos.mp ((div_pos_iff_of_pos_right hi).mp h₁)
  exact included_step hn hi (h₂.trans_le h₃)

end Quench.Potts.Kubo
end
