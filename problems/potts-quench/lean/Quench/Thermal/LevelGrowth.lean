module

public import Quench.Thermal.Levels

/-!
# Counting transfer levels

All levels through i+j=n have height at most 2(n+1), so a polynomial
bound on the total mass gives the same exponent for triangular counts.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real

namespace Quench.Thermal

open Quench.Tower
open scoped ENNReal

def layer (τ : Measure Transfer) (a : ℝ) (f : Transfer → ℝ) (i : ℕ × ℕ) :=
  levelMass τ a i.1 i.2 * f (level a i)

def layerSum (τ : Measure Transfer) (a : ℝ) (f : Transfer → ℝ) := ∑' i, layer τ a f i

variable {τ : Measure Transfer} {a b s : ℝ} {o : Offsets} {f : Transfer → ℝ}

theorem layer_hasSum (ha : 0 ≤ a) (hi : Integrable f τ) :
    HasSum (layer τ a f) (∫ p in range (level a), f p ∂τ) := by
  have h := hasSum_integral_iUnion (s := fun i => {level a i})
    (fun _ => measurableSet_singleton _)
    (fun _ _ hij => disjoint_singleton.mpr ((level_injective ha).ne hij)) hi.integrableOn
  simp only [iUnion_singleton_eq_range,integral_singleton,smul_eq_mul] at h
  exact h

theorem layer_summable (ha : 0 ≤ a) (hi : Integrable f τ) : Summable (layer τ a f) :=
  (layer_hasSum ha hi).summable

theorem TwoOffsets.integral (h : TwoOffsets τ o) (hi : Integrable f τ) :
    (∫ p, f p ∂τ) = layerSum τ o.α f + layerSum τ o.β f := by
  rw [layerSum,layerSum,(layer_hasSum o.positive.le hi).tsum_eq,
    (layer_hasSum o.β_pos.le hi).tsum_eq,← setIntegral_union (level_disjoint o)
      (countable_range _).measurableSet hi.integrableOn hi.integrableOn,
    Measure.restrict_eq_self_of_ae_mem h.cover]

theorem layer_le_integral (ha : 0 ≤ a) (hi : Integrable f τ) (hf : ∀ p, 0 ≤ f p)
    (n : ℕ) :
    ∑ i ∈ triangle n, layer τ a f i ≤ ∫ p, f p ∂τ := by
  have h := layer_hasSum ha hi
  refine (h.summable.sum_le_tsum _ (fun i _ => mul_nonneg (levelMass_nonneg _ _ _ _)
    (hf _))).trans ?_
  change (∑' i, layer τ a f i) ≤ _
  rw [h.tsum_eq]
  exact setIntegral_le_integral hi (ae_of_all _ hf)

def TransferCount (τ : Measure Transfer) (b : ℝ) : Prop :=
  ∃ C, 0 ≤ C ∧ ∀ M : ℝ, 1 ≤ M → τ {p | (p.1:ℝ) ≤ M} ≤ ENNReal.ofReal (C * M ^ b)

theorem TransferCount.level_growth (h : TransferCount τ b) (ha : a ∈ Icc 0 1) :
    Growth (levelMass τ a) b := by
  obtain ⟨C,hC,hc⟩ := h
  refine ⟨C*2^b + 1,by positivity,fun n => ?_⟩
  let S := {p : Transfer | (p.1:ℝ) ≤ 2*J n}
  have hm : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have hS : τ S ≤ ENNReal.ofReal (C * (2*J n) ^ b) := hc _ (by linarith [one_le_J n])
  have hi : Integrable (S.indicator (fun _ => (1:ℝ))) τ :=
    (integrable_indicator_iff hm).mpr (integrableOn_const (hS.trans_lt ENNReal.ofReal_lt_top).ne)
  have hh := layer_le_integral ha.1 hi (fun _ => indicator_nonneg (fun _ _ => zero_le_one) _) n
  refine le_trans ?_ (hh.trans ?_)
  · refine Finset.sum_le_sum fun i h' => ?_
    have hs : level a i ∈ S := by
      change ((level a i).1:ℝ) ≤ 2*J n
      rw [level_height ha.1,J]
      have ht : (i.1:ℝ) + i.2 ≤ n := by exact_mod_cast (mem_triangle _ _).mp h'
      linarith [ha.2,Nat.cast_nonneg (α := ℝ) n]
    rw [layer,indicator_of_mem hs,mul_one]
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one,Measure.real_def]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hS).trans ?_
  rw [ENNReal.toReal_ofReal (by have := J_pos n;positivity),
    Real.mul_rpow zero_le_two (J_pos n).le,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (lt_add_one _).le (Real.rpow_pos_of_pos (J_pos n) b).le

theorem TransferCount.combined (h : TransferCount τ b) (o : Offsets) :
    Growth (fun i j => levelMass τ o.α i j + levelMass τ o.β i j) b := by
  obtain ⟨C,hC,hc⟩ := h.level_growth (a := o.α) ⟨o.positive.le,by linarith [o.gap,o.upper]⟩
  obtain ⟨D,hD,hd⟩ := h.level_growth (a := o.β) ⟨o.β_pos.le,by linarith [o.upper,o.positive]⟩
  refine ⟨C+D,add_pos hC hD,fun n => ?_⟩
  rw [Finset.sum_add_distrib,add_mul]
  exact add_le_add (hc n) (hd n)

theorem TwoOffsets.phase (h : TwoOffsets τ o) (hg : TransferGrowth τ b)
    (he : ∀ i j, levelMass τ o.β i j = 0) : Phase τ (2*o.α) := by
  rw [phase_iff hg,h.integral (hg.error_integrable _),layerSum,layerSum]
  simp [layer,he,phaseError_zero.mpr (level_class o.positive.le _)]

end Quench.Thermal
end
