module

public import Quench.Thermal.Spacelike

/-!
# The transfer spectrum as a tempered measure

A short-distance exponent below two controls the inverse quadratic
weight in h. The angular frequency l may be arbitrarily large at
fixed h. Two smooth angular tests have enough joint decay even in
this case.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real

namespace Quench.Thermal

open Complex Quench.Tower
open scoped ENNReal

variable {τ : Measure Transfer} {b : ℝ} {f g : ℝ → ℝ}

theorem TransferGrowth.sFinite (h : TransferGrowth τ b) : SFinite τ := by
  have : IsFiniteMeasure (τ.withDensity transferWeight) :=
    isFiniteMeasure_withDensity_ofReal (h.integrable _ one_pos).hasFiniteIntegral
  have hz (p : Transfer) : transferWeight p ≠ 0 := (ENNReal.ofReal_pos.mpr (decay_pos _ _)).ne'
  have hf (p : Transfer) : transferWeight p ≠ ∞ := ENNReal.ofReal_ne_top
  rw [← withDensity_inv_same (μ := τ) transferWeight_measurable (ae_of_all _ hz) (ae_of_all _ hf)]
  infer_instance

theorem TransferGrowth.marginal (h : TransferGrowth τ b) :
    ∃ C, 0 ≤ C ∧ MarginalGrowth (fun _ => τ.map transferPoint) Prod.fst C b := by
  obtain ⟨C,hC,hc⟩ := h.near
  refine ⟨Real.exp 1 * C,by positivity,fun _ M hM => ?_⟩
  have hp : 0 < M := zero_lt_one.trans_le hM
  let F (p : Transfer) := Real.exp 1 * transferHeat M⁻¹ p
  have hi : Integrable F τ := (h.integrable _ (inv_pos.mpr hp)).const_mul _
  have hf : 0 ≤ᵐ[τ] F := ae_of_all _ fun p => mul_nonneg (Real.exp_pos _).le (decay_pos _ _).le
  have hu := hc _ (inv_pos.mpr hp) (inv_le_one_of_one_le₀ hM)
  rw [Real.inv_rpow hp.le,← div_eq_mul_inv,div_le_iff₀ (Real.rpow_pos_of_pos hp b)] at hu
  rw [Measure.map_apply transferPoint_embedding.measurable
    (measurableSet_le (f := fun q : Lab => |q.1|) (by fun_prop) measurable_const)]
  have hm : transferPoint ⁻¹' {q | |q.1| ≤ M} ⊆ {p | (1:ℝ≥0∞) ≤ ENNReal.ofReal (F p)} := by
    intro p hp'
    change |(p.1:ℝ)| ≤ M at hp'
    rw [abs_of_nonneg p.1.coe_nonneg] at hp'
    simp only [mem_ofPred_eq,F,transferHeat,decay,← Real.exp_add,ENNReal.one_le_ofReal,
      Real.one_le_exp_iff,neg_mul,inv_mul_eq_div,← sub_eq_add_neg,sub_nonneg]
    exact div_le_one_of_le₀ hp' hp.le
  refine ((measure_mono hm).trans (meas_ge_le_lintegral_div
    hi.aemeasurable.ennreal_ofReal one_ne_zero ENNReal.one_ne_top)).trans ?_
  rw [div_one,← ofReal_integral_eq_lintegral_ofReal hi hf,mul_assoc]
  apply ENNReal.ofReal_le_ofReal
  unfold F
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le

theorem TransferGrowth.count (h : TransferGrowth τ b) : TransferCount τ b := by
  obtain ⟨C,hC,hg⟩ := h.marginal
  refine ⟨C,hC,fun M hM => ?_⟩
  have he := hg 0 M hM
  rw [Measure.map_apply transferPoint_embedding.measurable
    (measurableSet_le (f := fun q : Lab => |q.1|) (by fun_prop) measurable_const)] at he
  refine (measure_mono (fun p hp => ?_)).trans he
  change |(p.1:ℝ)| ≤ M
  rw [abs_of_nonneg p.1.coe_nonneg]
  exact hp

theorem TransferGrowth.weight (h : TransferGrowth τ b) (hb : b < 2) :
    Integrable (fun p : Transfer => softWeight p.1) τ := by
  obtain ⟨C,hC,hg⟩ := h.marginal
  have hm := hg.mass continuous_fst hC hb 0
  rw [weighted,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hm
  have hc := (softWeight_continuous.comp (continuous_fst (Y := ℝ) (X := ℝ))).aestronglyMeasurable
    (μ := τ.map transferPoint)
  exact (integrable_map_measure hc transferPoint_embedding.measurable.aemeasurable).mp
    ⟨hc,(hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (softWeight_pos _).le)).mpr
      (hm.trans_lt ENNReal.ofReal_lt_top)⟩

def firstWave (p : Transfer) := ((p.1:ℝ)+p.2)/2
def secondWave (p : Transfer) := ((p.2:ℝ)-p.1)/2

def centerPacket (f g : ℝ → ℝ) (p : Transfer) :=
  wave p.2 π * (packet f (firstWave p) * packet g (secondWave p))

theorem centerPacket_bound (hf : Interior f) (hg : Interior g) :
    ∃ C, 0 ≤ C ∧ ∀ p, ‖centerPacket f g p‖ ≤ C * softWeight p.1 := by
  obtain ⟨A,hA,ha⟩ := packet_bound hf.smooth hf.compact
  obtain ⟨B,hB,hb⟩ := packet_bound hg.smooth hg.compact
  refine ⟨A*B*4,by positivity,fun p => ?_⟩
  have hw : |(p.1:ℝ)| ≤ 2 * (|firstWave p| + |secondWave p|) := by
    have hh := abs_sub (firstWave p) (secondWave p)
    rw [show firstWave p - secondWave p = p.1 by unfold firstWave secondWave;ring] at hh
    linarith [abs_nonneg (p.1:ℝ)]
  rw [centerPacket,norm_mul,norm_wave,one_mul,norm_mul]
  refine (mul_le_mul (ha _) (hb _) (norm_nonneg _) ((norm_nonneg _).trans (ha _))).trans ?_
  rw [mul_mul_mul_comm,mul_assoc (A*B)]
  exact mul_le_mul_of_nonneg_left (softWeight_product hw) (by positivity)

theorem TransferGrowth.packet (h : TransferGrowth τ b) (hb : b < 2)
    (hf : Interior f) (hg : Interior g) : Integrable (centerPacket f g) τ := by
  obtain ⟨C,_,hc⟩ := centerPacket_bound hf hg
  refine ((h.weight hb).const_mul C).mono' ?_ (ae_of_all _ hc)
  have h₁ := packet_continuous hf.smooth.continuous hf.compact
  have h₂ := packet_continuous hg.smooth.continuous hg.compact
  apply Continuous.aestronglyMeasurable
  unfold centerPacket firstWave secondWave wave
  fun_prop

end Quench.Thermal
end
