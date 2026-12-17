import Kpz.ModeExclusion.PulseTransfer
import Kpz.ModeExclusion.PhysicalPlateau
import Kpz.ModeExclusion.WindowGap

/-!
# A fourth-order distinction in the order of physical limits

At fixed time and fixed observation length take the exchange scaling
limit first. The covariance of centered block squares then has a strictly
positive lower bound after spatial and temporal averaging. This rules
out agreement of all fixed block-square correlations with a single
stationary growth mode, without an assumption on existence of the
scaling limit or on the density of its spin response.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open Kpz.LaxFamily MeasureTheory

namespace Kpz.ModeExclusion.Microscopic

variable {d a : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
    (ha₁ : 1 ≤ a) (ha : a < d) (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1)

include ha₁ ha hh ht hn

theorem exchange_plateau {T : ℕ} (hT : 0 < T) {b : ℝ} (hb : b < exchangeFloor d a / 6) :
    ∀ᶠ M in atTop, ∀ᶠ N in atTop, b ≤ lagAverage (observed q N) T M := by
  obtain ⟨S,hS,hP,_⟩ := permLaxFamilyExists d (by omega)
  rw [←exchangeFloor_eq ha₁ ha,mul_div_assoc] at hb
  exact plateau hS ha₁ ha hh ht hn (Quantum.transfer hS ha ha₁ hP) hT (by linarith only [hb])

theorem exchange_plateau_limit {A : ℕ → ℕ → ℝ}
    (hl : ∀ t M, Tendsto (fun N => observed q N t M) atTop (𝓝 (A t M))) :
    LowerGrid (exchangeFloor d a / 6) (lagAverage A) := by
  obtain ⟨S,hS,hP,_⟩ := permLaxFamilyExists d (by omega)
  rw [←exchangeFloor_eq ha₁ ha,mul_div_assoc,mul_div_cancel_left₀ _ (by norm_num : (6:ℝ) ≠ 0)]
  exact plateau_limit hS ha₁ ha hh ht hn (Quantum.transfer hS ha ha₁ hP) hl

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Process Ω}

theorem ordered_gap (h : GrowthMode μ Z) {b : ℝ} (hb : b < exchangeFloor d a / 6) :
    ∀ᶠ T in atTop, ∀ᶠ M in atTop, ∀ᶠ N in atTop,
      b ≤ lagAverage (observed q N) T M - lagAverage h.squareCov T M := by
  obtain ⟨c,hc,hc'⟩ := exists_between hb
  filter_upwards [h.averaged_square_small (c-b) (sub_pos.mpr hc),
    eventually_gt_atTop (0:ℕ)] with T hT ht'
  filter_upwards [hT, exchange_plateau ha₁ ha hh ht hn ht' hc'] with M hM hm'
  filter_upwards [hm'] with N hN
  linarith only [hN,hM]

omit ha₁ ha in
theorem excludes_growth (hd : 2 ≤ d) (h : GrowthMode μ Z) :
    ¬ ∀ t M, Tendsto (fun N => observed q N t M) atTop (𝓝 (h.squareCov t M)) := by
  intro hl
  have ha' : 1 < d := hd
  exact (exchange_plateau_limit le_rfl ha' hh ht hn hl).not_upper
    (div_pos (exchangeFloor_pos le_rfl ha') (by norm_num)) h.averaged_square_small

set_option maxHeartbeats 800000 in
theorem field_lower (h : StationaryBlock μ Z 1) {f D : ℝ → ℝ}
    (hs : SpinScale (spin μ Z) f D)
    (hc : Conserved h.evolution h.static.triple.Z)
    (hl : ∀ t M, Tendsto (fun N => observed q N t M) atTop
      (𝓝 (selfGrid h.evolution h.static.triple.Q t M))) :
    LowerGrid (exchangeFloor d a) (sumTest (statistic μ (Kpz.ModeExclusion.change Z))) := by
  obtain ⟨S,hS,hP,_⟩ := permLaxFamilyExists d (by omega)
  apply block_lower hS ha₁ ha hh ht hn (Quantum.transfer hS ha ha₁ hP)
    h.block_field (f:=f) (D:=D) _ hc hl
  refine ⟨hs.weight,hs.finite,hs.mass,hs.grows,hs.sublinear,fun t ht x => ?_⟩
  rw [h.correlation_eq ht.le,h.correlation_eq le_rfl]
  exact hs.covariance t ht x

end Kpz.ModeExclusion.Microscopic
