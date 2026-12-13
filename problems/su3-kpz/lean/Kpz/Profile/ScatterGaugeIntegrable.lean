import Kpz.Profile.ScatterGaugeIncoming

/-!
# Integrable envelopes in the half-plane

The same elementary tail controls the residual intensity with two
powers of rapidity and the transported width difference with its
one additional factor of rapidity.
-/
noncomputable section
open Set Filter Topology Real MeasureTheory
open scoped ContDiff
namespace Kpz.Profile.Gauge
open Scatter Scatter.Cell

variable {d : ℕ} [NeZero d] {C : Cutoff} {ε r s v : ℝ}

namespace Shear

variable {h B : ℝ} {p : Place}

lemma shape_measurable (C : Cutoff) (d : ℕ) [NeZero d] :
    Measurable (fun p : Place => shape C d p.1 p.2) :=
  measurable_continuumWeight C NeZero.one_le 1 zero_lt_one

lemma move_measurable (s : ℝ) : Measurable (move s) := by unfold move den square;fun_prop

lemma source_measurable (C : Cutoff) (d : ℕ) [NeZero d] (ε : ℝ) :
    Measurable (source C d ε) :=
  (shape_measurable C d).indicator (measurableSet_le (by fun_prop) measurable_const)

lemma transported_measurable (C : Cutoff) (d : ℕ) [NeZero d] (ε s : ℝ) :
    Measurable (transported C d ε s) :=
  ((source_measurable C d ε).comp (move_measurable _)).div (by unfold den;fun_prop)

lemma residual_measurable (C : Cutoff) (d : ℕ) [NeZero d] (ε s : ℝ) :
    Measurable (residual C d ε s) :=
  ((transported_measurable C d ε s).sub (shape_measurable C d)).div_const ε

lemma incoming_measurable (ε s : ℝ) : Measurable (incoming ε s) :=
  ((Measurable.indicator (by unfold den;fun_prop)
    (show MeasurableSet (retained ε) from measurableSet_le (by fun_prop) measurable_const)).sub
    measurable_const).div_const ε

def slabTail (B : ℝ) (p : Place) :=
  (Icc (1/4:ℝ) 4).indicator (fun _ => B) p.1 * tail p.2

lemma slab_integrable (B : ℝ) : Integrable (slabTail B) := by
  have h : Integrable ((Icc (1/4:ℝ) 4).indicator (fun _ => B)) :=
    IntegrableOn.integrable_indicator (integrableOn_const (by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) measurableSet_Icc
  exact h.mul_prod tail_integrable

lemma slab_of_bound {f : Place → ℝ}
    (hz : f p ≠ 0 → p ∈ zone) (hb : p ∈ zone → |f p| ≤ B*tail p.2) :
    ‖f p‖ ≤ slabTail B p := by
  rw [Real.norm_eq_abs,slabTail]
  by_cases h : p ∈ zone
  · rw [Set.indicator_of_mem (show p.1 ∈ Icc (1/4:ℝ) 4 from h)]
    exact hb h
  rw [Set.indicator_of_notMem (show p.1 ∉ Icc (1/4:ℝ) 4 from h),zero_mul,
    not_ne_iff.mp (mt hz h),abs_zero]

lemma integrable_of_bound {f : Place → ℝ} (hf : Measurable f) (_hB : 0 ≤ B)
    (hz : ∀ p ∈ upper, f p ≠ 0 → p ∈ zone)
    (hb : ∀ p ∈ upper, p ∈ zone → |f p| ≤ B*tail p.2) :
    IntegrableOn f upper := by
  refine (slab_integrable B).integrableOn.mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurable_upper] with p hp
  exact slab_of_bound (hz p hp) (hb p hp)

lemma residual_integrable (he : 0 < ε) (hε : ε ≤ 1/128) (hs : |s| ≤ 1)
    (C : Cutoff) (d : ℕ) [NeZero d] :
    IntegrableOn (fun p => (1+|p.2|)^2*|residual C d ε s p|) upper := by
  obtain ⟨B,hB,h⟩ := residual_bound C d
  have hm := residual_measurable C d ε s
  apply integrable_of_bound (by fun_prop) (zero_le_one.trans hB)
  · intro p hp hf
    exact clipped (C := C) (d := d) he hε hs hp (fun hz => hf (by simp [hz]))
  intro p hp _
  rw [abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (h ε he hε s hs p hp) (sq_nonneg _)).trans_eq ?_
  unfold tail
  field_simp

lemma weighted_residual (he : 0 < ε) (hε : ε ≤ 1/128) (hs : |s| ≤ 1)
    (C : Cutoff) (d : ℕ) [NeZero d] :
    IntegrableOn (fun p => p.1^2*residual C d ε s p) upper := by
  obtain ⟨B,hB,h⟩ := residual_bound C d
  have hm := residual_measurable C d ε s
  apply integrable_of_bound (by fun_prop) (by positivity : 0 ≤ 16*B)
  · intro p hp hf
    exact clipped (C := C) (d := d) he hε hs hp (fun hz => hf (by simp [hz]))
  intro p hp hz
  have h₁ : p.1^2 ≤ 16 := by nlinarith [show 0 < p.1 from hp,show p.1 ≤ 4 from hz.2]
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul h₁ (h ε he hε s hs p hp) (abs_nonneg _) (by norm_num)).trans ?_
  rw [tail,←mul_div_assoc,←mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by linarith [abs_nonneg p.2]) (by decide))

end Shear
end Kpz.Profile.Gauge
