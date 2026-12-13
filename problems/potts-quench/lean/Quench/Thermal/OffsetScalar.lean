module

public import Quench.Thermal.OffsetConverse

/-!
# One scalar test for the allowed transfer levels

The error combines a clipped departure from the lower threshold and
the product of the two squared phase errors. In the full range of
admissible slacks its vanishing, together with the momentum readings,
is necessary and sufficient. In particular the test tolerates either
phase on the original sequence.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real

namespace Quench.Thermal

open Quench.Tower

def offsetScore (o : Offsets) (ε : ℝ) (p : Transfer) :=
  min 1 (max 0 (|(p.2:ℝ)| - ε - p.1)) +
    ‖phaseFactor (2*o.α) p - 1‖^2 * ‖phaseFactor (2*o.β) p - 1‖^2

def Allowed (o : Offsets) (ε : ℝ) (p : Transfer) :=
  |(p.2:ℝ)| - ε ≤ p.1 ∧ (ClassAt (2*o.α) p ∨ ClassAt (2*o.β) p)

variable {ν : ℕ → Measure Lab} {σ : ℕ → ℝ → FiniteMeasure ℝ}
    {N : ℕ → ℝ} {A c b ε : ℝ} {ρ : ℕ → Measure Transfer} {o : Offsets}

theorem offsetScore_bound (o : Offsets) (ε : ℝ) (p : Transfer) : offsetScore o ε p ∈ Icc 0 17 := by
  have hh := mul_le_mul (phaseScore_bound (2*o.α) p).2 (phaseScore_bound (2*o.β) p).2
    (sq_nonneg _) (by norm_num)
  unfold offsetScore
  refine ⟨add_nonneg (le_min zero_le_one (le_max_left _ _)) (by positivity),?_⟩
  exact (add_le_add (min_le_left _ _) hh).trans (by norm_num)

theorem offsetScore_zero (o : Offsets) (ε : ℝ) (p : Transfer) :
    offsetScore o ε p = 0 ↔ Allowed o ε p := by
  have he (v : ℝ) : min 1 (max 0 v) = 0 ↔ v ≤ 0 := by
    constructor
    · intro h
      exact le_of_not_gt (fun hv => (lt_min one_pos (lt_max_of_lt_right hv)).ne' h)
    · intro h
      rw [max_eq_left h,min_eq_right zero_le_one]
  rw [offsetScore,add_eq_zero_iff_of_nonneg (le_min zero_le_one (le_max_left _ _))
    (by positivity),he,sub_nonpos,mul_eq_zero,sq_eq_zero_iff,sq_eq_zero_iff,norm_eq_zero,
    norm_eq_zero,sub_eq_zero,sub_eq_zero,phaseFactor_one,phaseFactor_one]
  rfl

theorem Expansion.offset_scalar (e : Expansion ν ρ N) (h : Chain ν σ N A c b)
    (o : Offsets) (ε : ℝ) :
    (∀ τ, TransferCluster ρ τ → ∀ᵐ p ∂τ, Allowed o ε p) ↔
      Tendsto (fun i => ∫ p, dampedScore (offsetScore o ε) p ∂ρ i) atTop (𝓝 0) := by
  have hc : Continuous (offsetScore o ε) := by unfold offsetScore phaseFactor;fun_prop
  have hf := dampedScore_controlled hc (by norm_num : (0:ℝ) ≤ 17) (offsetScore_bound o ε)
  refine e.test_criterion h hf (P := fun τ => ∀ᵐ p ∂τ, Allowed o ε p) fun τ hg => ?_
  have hi := hf.integrable (attenuate_integrable (transferHeat_positive _) 0
    (hg.integrable _ (by norm_num)))
  have hp (p : Transfer) : 0 ≤ dampedScore (offsetScore o ε) p :=
    mul_nonneg (decay_pos _ _).le (offsetScore_bound _ _ _).1
  rw [integral_eq_zero_iff_of_nonneg hp hi]
  have hz (p : Transfer) : dampedScore (offsetScore o ε) p = 0 ↔ Allowed o ε p := by
    rw [dampedScore,mul_eq_zero,or_iff_right (decay_pos _ _).ne',offsetScore_zero]
  exact ⟨fun hu => hu.mono (fun p hp => (hz p).mpr hp),
    fun hu => hu.mono (fun p hp => (hz p).mp hp)⟩

theorem Expansion.offset_scalar_criterion (e : Expansion ν ρ N) (h : Chain ν σ N A c b)
    (hn : NormalizedModes σ) (hb : b < min (2*o.p) o.B)
    (he : ε ∈ Ico (-(2*o.α)) (2*(1-o.β))) :
    ThermalLimit σ (profile (2*o.α)) ↔
      Tendsto (fun i => ∫ p, dampedScore (offsetScore o ε) p ∂ρ i) atTop (𝓝 0) ∧
      MomentumReadings ν := by
  rw [← e.offset_scalar h]
  have hx := offset_range o
  refine ⟨fun ht => ⟨fun τ hc => ?_,h.readings hx.1 hx.2 ht⟩,
    fun ⟨ht,hp⟩ => e.offsets h hn hb (fun _ hc => TwoOffsets.of_threshold he.2 (ht _ hc)) hp⟩
  rw [(e.transfer_clusters h hn hx.1 hx.2).mp ht _ hc]
  exact (exactTransfer_threshold hx.1).mono fun _ hu => ⟨by linarith [hu.1,he.1],Or.inl hu.2⟩

theorem Expansion.magnetic_scalar_criterion (e : Expansion ν ρ N) (h : Chain ν σ N A c b)
    (hn : NormalizedModes σ) (hb : b < 2/3) (he : ε ∈ Ico (-(2/15)) (2/3)) :
    ThermalLimit σ (profile (2/15)) ↔
      Tendsto (fun i => ∫ p, dampedScore (offsetScore magnetic ε) p ∂ρ i) atTop (𝓝 0) ∧
      MomentumReadings ν := by
  have h₁ : b < min (2*magnetic.p) magnetic.B := by norm_num [magnetic,Offsets.p,Offsets.B];exact hb
  have h₂ : ε ∈ Ico (-(2*magnetic.α)) (2*(1-magnetic.β)) := by
    norm_num [magnetic]
    exact he
  simpa only [magnetic,mul_one_div] using e.offset_scalar_criterion h hn h₁ h₂

end Quench.Thermal
end
