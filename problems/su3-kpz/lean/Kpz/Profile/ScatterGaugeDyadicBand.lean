import Kpz.Profile.ScatterGaugeCurrent

/-!
# Dyadic comparisons of the Green exponentials

The common physical current vector can be used at two cutoffs whenever
the lattice scale dominates both thresholds. Doubling the threshold
exponent suffices uniformly for neighbouring cutoffs.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Cut.JointRows
open Scatter Scatter.Cell Gauge

variable {d n : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η N x t k K B R H L δ u v A : ℝ}
  {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {ν : Measure X} [IsProbabilityMeasure ν] {r : ℝ≥0}
  {κ : Kernel ℝ Ω} [IsMarkovKernel κ] {F : ℝ × Ω → X → ℂ}
  {Z : ℝ × Ω → PhaseState} {μ : Measure PhaseState} [IsProbabilityMeasure μ]
variable {C : Cutoff} [NeZero (d-1)] (J : JointRows hS q Q κ)

variable {J} {M D : ℝ}

lemma cut_triangle {U V W : ℝ × Ω → ℂ}
    (hv : Measurable V) (hw : Measurable W)
    (hi : Integrable (cutDensity U V) (brillouin ⊗ₘ κ))
    (hj : Integrable (cutDensity U W) (brillouin ⊗ₘ κ)) (N : ℝ) :
    Integrable (cutDensity V W) (brillouin ⊗ₘ κ) ∧
    cutVariance N κ V W ≤ 2*(cutVariance N κ U V+cutVariance N κ U W) := by
  have h (p) : cutDensity V W p ≤ 2*(cutDensity U V p + cutDensity U W p) := by
    unfold Gauge.cutDensity
    rw [←add_div,←mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have hp := norm_sub_le_norm_sub_add_norm_sub (V p) (U p) (W p)
    rw [norm_sub_rev (V p) (U p)] at hp
    nlinarith only [sq_nonneg (‖U p - V p‖-‖U p - W p‖),
      pow_le_pow_left₀ (norm_nonneg _) hp 2]
  have hk : Integrable (cutDensity V W) (brillouin ⊗ₘ κ) := by
    refine ((hi.add hj).const_mul 2).mono' (cutDensity_measurable hv hw).aestronglyMeasurable
      (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (cutDensity_nonneg _ _ _)]
    exact h p
  refine ⟨hk,?_⟩
  unfold cutVariance
  rw [←add_div,←mul_div_assoc,←integral_add hi hj,←integral_const_mul]
  exact div_le_div_of_nonneg_right (integral_mono hk ((hi.add hj).const_mul _) h) (sq_nonneg _)

lemma band_measurable (J : JointRows hS q Q κ) (C : Cutoff) (N ε x t : ℝ) :
    Measurable (J.bandDynamics C N ε x t) := by
  have h₁ := J.measurable_band C 0 (ε*N)
  have h₂ := J.measurable_band C 1 (ε*N)
  unfold bandDynamics Angle.unit
  fun_prop

theorem VectorApproximation.dyadic (h : J.VectorApproximation C B M A D)
    (ha : 0 < A) (hd : 0 < D) (hM : 0 ≤ M)
    (he : 0 < ε) (hu : ε < 1/4) (hη : ε/2 ≤ η) (hη' : η ≤ ε)
    (hn : ε^(-(2*A)) ≤ N)
    (hx : |x| ≤ M*ε^(-(1/32:ℝ))) (ht : |t| ≤ M*ε^(-(1/32:ℝ))) :
    Integrable (cutDensity (J.bandDynamics C N ε x t) (J.bandDynamics C N η x t))
      (brillouin ⊗ₘ κ) ∧
    cutVariance N κ (J.bandDynamics C N ε x t) (J.bandDynamics C N η x t) ≤
      16*D*ε^(1/3:ℝ) := by
  have hp : 0 < η := by linarith
  have hm : ε^(-A) ≤ η^(-A) := Real.rpow_le_rpow_of_nonpos hp hη' (by linarith)
  have hm' : η^(-A) ≤ N := by
    refine le_trans ?_ hn
    rw [show -(2*A)=(2:ℝ)*(-A) by ring,Real.rpow_mul he.le,Real.rpow_two]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)
  have hs := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hp hη'
    (by norm_num : -(1/32:ℝ) ≤ 0)) hM
  have hl := h.vector he hu (hm.trans hm') hx ht
  have hr := h.vector hp (hη'.trans_lt hu) hm' (hx.trans hs) (ht.trans hs)
  obtain ⟨hi,hb⟩ := cut_triangle (J.band_measurable _ _ _ _ _)
    (J.band_measurable _ _ _ _ _) hl.1 hr.1 N
  have he' := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp.le hη' (by norm_num : (0:ℝ) ≤ 1/3)) hd.le
  exact ⟨hi,by linarith only [hl.2.1,hr.2.1,hb,he']⟩

end Kpz.Profile.Cut.JointRows
