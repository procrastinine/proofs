import Kpz.ModeExclusion.PulseSubgraph
import Kpz.ModeExclusion.PulseEnvelope
import Kpz.Profile.ScatterMarkedLaw

/-!
# Integrating the active-row displacement

At fixed macroscopic time the rate on a slab of width O(ε) decays as
(ε+|v|)⁻⁵. A quadratic envelope can therefore be integrated with only
one inverse power of ε left.
-/
noncomputable section
open Filter Topology MeasureTheory Real Set
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell Kpz.LaxFamily
open scoped NNReal ENNReal

namespace Kpz.ModeExclusion.Quantum

variable {d n k m : ℕ} {S : Kpz.LaxFamily.Setting n d}
    {N b v ε δ C H B t s : ℝ} {c : Cutoff}


def widthTail (ε : ℝ) (y : Cell.Label d) :=
  1 * ((slab ε).indicator (fun _ => (1:ℝ)) y.2.1 * (ε⁻¹^2 * tail (ε⁻¹*y.2.2)))

lemma widthTail_eq (he : 0 < ε) (y : Cell.Label d) :
    widthTail ε y =
      (slab ε).indicator (fun _ => (1:ℝ)/(ε+|y.2.2|)^2) y.2.1 := by
  by_cases hy : y.2.1 ∈ slab ε
  · rw [widthTail,Set.indicator_of_mem hy,Set.indicator_of_mem hy,tail,abs_mul,
      abs_of_pos (inv_pos.mpr he)]
    have ha : 1 + ε⁻¹ * |y.2.2| = (ε+|y.2.2|)/ε := by field_simp
    rw [ha]
    field_simp
  simp [widthTail,hy]

lemma widthTail_mass (d : ℕ) (he : 0 < ε) :
    Integrable (widthTail ε) (base d) ∧
      (∫ y, widthTail ε y ∂base d) = 5*(Fintype.card (Cell.Class d):ℝ) := by
  let F := (slab ε).indicator (fun _ => (1:ℝ))
  let G (v : ℝ) := ε⁻¹^2 * tail (ε⁻¹*v)
  have hi : Integrable F := IntegrableOn.integrable_indicator
    (integrableOn_const (by rw [slab,Real.volume_Icc];exact ENNReal.ofReal_ne_top)) measurableSet_Icc
  have hj : Integrable G :=
    ((integrable_comp_mul_left_iff tail (inv_pos.mpr he).ne').mpr tail_integrable).const_mul _
  have hk : Integrable (fun _ : Cell.Class d => (1:ℝ)) Measure.count := integrable_const _
  refine ⟨hk.mul_prod (hi.mul_prod hj),?_⟩
  change (∫ y : Cell.Label d, 1 * (F y.2.1 * G y.2.2) ∂base d) = _
  rw [base,integral_prod_mul (fun _ => (1:ℝ)) (fun y : ℝ × ℝ => F y.1 * G y.2),
    integral_prod_mul F G,integral_count,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  unfold F G slab
  rw [integral_indicator_const _ measurableSet_Icc,Real.volume_real_Icc,
    max_eq_left (by linarith : 0 ≤ 3*ε-ε/2),integral_const_mul,Measure.integral_comp_mul_left,
    inv_inv,abs_of_pos he,smul_eq_mul,smul_eq_mul,tail_mass]
  field_simp
  ring

variable (w : Cell.Window c d B ε N)

include w in
lemma window_tail (t : ℝ) (y : Cell.Label d) :
    quantumRate c d ε N 0 t y * (ε+|y.2.2|)^2 ≤ (2*B*|t|/ε)*widthTail ε y := by
  have he := w.positive
  have h₁ := w.bounds.one
  rw [widthTail_eq he,quantumRate,quantum,zero_mul,zero_add]
  by_cases hy : y.2.1 ∈ slab ε
  · rw [Set.indicator_of_mem hy]
    have h := (w.bounds.bound y.1.1 1).scaled_bound he w.scale w.wide y.2.1 y.2.2
    change |scaledWeight _ _ _ 1 _ _ _ _| ≤ 2*B/(ε+|y.2.2|)^5 at h
    have hp (s : Bool) (z : ℝ) : part s z ≤ |z| := by
      unfold part
      split
      · exact max_le (le_abs_self _) (abs_nonneg _)
      · exact max_le (neg_le_abs _) (abs_nonneg _)
    refine (mul_le_mul_of_nonneg_right (hp _ _) (sq_nonneg _)).trans ?_
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (abs_nonneg _))
      (sq_nonneg _)).trans ?_
    have hx : 0 < ε+|y.2.2| := by positivity
    field_simp
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _)
  have hb : y.2.1 ∉ Cell.band ε N := fun hy' => hy (in_slab w.scale w.wide hy')
  have hc := (off_support c d (height y.1.1) he w.scale w.wide hb 0 t y.2.2).1
  simp only [quantum,zero_mul,zero_add] at hc
  rw [hc,part_zero,Set.indicator_of_notMem hy,zero_mul,mul_zero]

end Kpz.ModeExclusion.Quantum
