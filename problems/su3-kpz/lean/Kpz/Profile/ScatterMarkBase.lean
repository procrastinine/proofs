import Kpz.Profile.ScatterCellSigns
import Kpz.Profile.ScatterRapidityTail
import Kpz.Profile.ScatterSubgraphCoupling

/-!
# The dominating law for signed rectangular samples

The reference measure counts heights and signs and is Lebesgue in
the two real coordinates. Only the rapidity tail and the width of a
fixed slab are needed to bound all its relevant marginals. Neither
coordinate of the reference law depends on the quantum scale N.
-/

noncomputable section

open Set MeasureTheory

namespace Kpz.Profile.Scatter.Cell

abbrev Class (d : ℕ) := Fin (d - 1) × Bool
abbrev Label (d : ℕ) := Class d × (ℝ × ℝ)
abbrev Mark (d : ℕ) := Label d × ℝ
abbrev base (d : ℕ) : Measure (Label d) := Measure.count.prod (volume.prod volume)

variable {d : ℕ} {C : Cutoff} {ε N B : ℝ}

def majorant (d : ℕ) (B ε x t : ℝ) (y : Label d) := envelope B ε x t y.2.1 y.2.2

def quantumRate (C : Cutoff) (d : ℕ) (ε N x t : ℝ) (y : Label d) :=
  part y.1.2 (quantum C d (height y.1.1) ε N x t y.2.1 y.2.2)

def classicalRate (C : Cutoff) (d : ℕ) (ε x t : ℝ) (y : Label d) :=
  part y.1.2 (classical C d ε x t y.2.1 y.2.2)

lemma quantumRate_measurable (C : Cutoff) (d : ℕ) (ε N x t : ℝ) :
    Measurable (quantumRate C d ε N x t) :=
  measurable_from_prod_countable_right fun i =>
    (measurable_part i.2).comp (measurable_quantum C d (height i.1) ε N x t)

lemma classicalRate_measurable (C : Cutoff) (hd : 1 ≤ d) (he : 0 < ε) (x t : ℝ) :
    Measurable (classicalRate C d ε x t) :=
  measurable_from_prod_countable_right fun i =>
    (measurable_part i.2).comp (measurable_classical C hd he x t)

def slabWeight (B ε x t : ℝ) := (slab ε).indicator (fun _ => scaleBound B ε x t)

lemma slabWeight_integrable (B ε x t : ℝ) : Integrable (slabWeight B ε x t) := by
  unfold slabWeight slab
  exact IntegrableOn.integrable_indicator (integrableOn_const (by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) measurableSet_Icc

lemma majorant_eq (B ε x t : ℝ) (y : Label d) :
    majorant d B ε x t y = 1 * (slabWeight B ε x t y.2.1 * tail y.2.2) := by
  rw [majorant, envelope, slabWeight, Set.indicator_mul_const, one_mul]

lemma majorant_density (d : ℕ) (hb : 1 ≤ B) (ε x t : ℝ) :
    Density (base d) (majorant d B ε x t) := by
  refine ⟨(measurable_envelope B ε x t).comp measurable_snd,
    fun y => envelope_nonneg hb _ _ _ _ _, ?_⟩
  have h : Integrable (fun _ : Class d => (1 : ℝ)) Measure.count := integrable_const _
  simp_rw [show majorant d B ε x t =
    fun y : Label d => 1 * (slabWeight B ε x t y.2.1 * tail y.2.2) from
      funext (majorant_eq B ε x t)]
  exact h.mul_prod ((slabWeight_integrable B ε x t).mul_prod tail_integrable)

def marginal (d : ℕ) (B ε x t : ℝ) :=
  (Fintype.card (Class d) : ℝ) * (volume.real (slab ε) * scaleBound B ε x t)

lemma marginal_pos (d : ℕ) (hb : 1 ≤ B) (ε x t : ℝ) : 0 ≤ marginal d B ε x t :=
  mul_nonneg (by positivity) (mul_nonneg measureReal_nonneg (scaleBound_nonneg hb _ _ _))

lemma marginal_le (d : ℕ) (hb : 1 ≤ B) (he : 0 < ε) (hu : ε < 1/4) (x t : ℝ) :
    marginal d B ε x t ≤ 2 * d * scaleBound B ε x t := by
  have h₁ : (Fintype.card (Class d) : ℝ) ≤ 2 * d := by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    linarith [show ((d - 1 : ℕ) : ℝ) ≤ d by exact_mod_cast Nat.sub_le d 1]
  have h₂ : volume.real (slab ε) ≤ 1 := by
    rw [slab, Real.volume_real_Icc]
    exact max_le (by linarith) zero_le_one
  have hp := scaleBound_nonneg hb ε x t
  exact mul_le_mul h₁ (mul_le_of_le_one_left hp h₂)
    (mul_nonneg measureReal_nonneg hp) (by positivity)

theorem majorant_marginal (d : ℕ) (B ε x t : ℝ) {S : Set ℝ} (hs : MeasurableSet S) :
    (∫ y in {y : Label d | y.2.2 ∈ S}, majorant d B ε x t y ∂base d) =
      marginal d B ε x t * ∫ v in S, tail v := by
  have hT : MeasurableSet {y : Label d | y.2.2 ∈ S} :=
    (measurable_snd.comp measurable_snd) hs
  have hE : {y : Label d | y.2.2 ∈ S}.indicator (majorant d B ε x t) =
      fun y : Label d => 1 * (slabWeight B ε x t y.2.1 * S.indicator tail y.2.2) := by
    funext y
    by_cases h : y.2.2 ∈ S <;> simp [Set.indicator, h, majorant_eq]
  rw [← integral_indicator hT, hE, base,
    integral_prod_mul (fun _ => (1 : ℝ)) (fun p : ℝ × ℝ =>
      slabWeight B ε x t p.1 * S.indicator tail p.2),
    integral_prod_mul, integral_indicator hs, slabWeight,
    integral_indicator (show MeasurableSet (slab ε) from measurableSet_Icc),
    setIntegral_const, smul_eq_mul, integral_count, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, mul_one, marginal]
  ring

lemma majorant_mass (d : ℕ) (B ε x t : ℝ) :
    (∫ y, majorant d B ε x t y ∂base d) = marginal d B ε x t * 2 := by
  simpa only [Set.mem_univ, Set.ofPred_true, Measure.restrict_univ, tail_mass] using
    majorant_marginal d B ε x t MeasurableSet.univ

end Kpz.Profile.Scatter.Cell
