module

public import Quench.Thermal.Crossing.Heat

/-!
# A positive joint transfer measure built from level weights
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Thermal

open Complex Metric Set
open scoped Real

variable {a b r d t B C : ℝ} {z : ℂ} {n : ℕ}

open MeasureTheory

namespace WindowGrowth

variable {ι : Type*} [Countable ι] {w : ι → ℝ} {P : ι → Transfer}

/-- This construction retains the original angular frequencies and
coalesces labels with identical energy and momentum. -/
def measure (w : ι → ℝ) (P : ι → Transfer) : Measure Transfer :=
  Measure.sum fun i => ENNReal.ofReal (w i) • Measure.dirac (P i)

theorem support {Q : Transfer → Prop} (h : ∀ i, w i ≠ 0 → Q (P i)) :
    ∀ᵐ p ∂measure w P, Q p := by
  rw [measure,Measure.ae_sum_iff]
  intro i
  by_cases hi : w i = 0
  · simp [hi]
  apply Measure.ae_smul_measure
  rw [ae_dirac_eq]
  exact h i hi

theorem integrable (hw : ∀ i, 0 ≤ w i)
    (hs : Summable fun i => w i * Real.exp (-r * ((P i).1:ℝ))) :
    Integrable (transferHeat r) (measure w P) := by
  refine integrable_sum_measure
    (fun i => (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top) ?_
  refine hs.congr fun i => ?_
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hw i),smul_eq_mul,
    transferHeat,Real.norm_of_nonneg (decay_pos _ _).le]
  rfl

theorem growth (h : WindowGrowth w (fun i => ((P i).1:ℝ)) b)
    (hb : 0 ≤ b) (hw : ∀ i, 0 ≤ w i) : TransferGrowth (measure w P) b := by
  obtain ⟨K,hK,ht⟩ := h.heat hb hw (fun i => (P i).1.coe_nonneg)
  refine ⟨fun s hs => ?_,K,hK,fun s hs hs' => ?_⟩
  · have hu := (ht (min s 1) ⟨lt_min hs one_pos,min_le_right _ _⟩).1
    exact integrable hw (hu.of_nonneg_of_le (fun i => mul_nonneg (hw _) (Real.exp_pos _).le)
      (fun i => mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (neg_le_neg (min_le_left s 1)) (P i).1.coe_nonneg)) (hw _)))
  obtain ⟨hj,hk⟩ := ht s ⟨hs,hs'⟩
  rw [measure,integral_sum_measure (integrable hw hj)]
  refine le_trans (le_of_eq ?_) hk
  congr 1
  exact tsum_congr fun i => by
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hw i),smul_eq_mul]
    rfl

omit [Countable ι] in
theorem wave (h : TransferGrowth (measure w P) b) (hw : ∀ i, 0 ≤ w i)
    (θ : ℝ) (hz : 0 < z.re) :
    spatial (measure w P) θ z = ∑' i, (w i:ℂ)*transferWave θ z (P i) := by
  have hi : Integrable (transferWave θ z) (measure w P) :=
    (h.integrable z.re hz).mono' (transferWave_measurable _ _).aestronglyMeasurable
      (ae_of_all _ fun _ => (transferWave_norm _ _ _).le)
  rw [spatial,measure,integral_sum_measure hi]
  exact tsum_congr fun i => by
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hw i),real_smul]

end WindowGrowth

end Quench.Thermal
end
