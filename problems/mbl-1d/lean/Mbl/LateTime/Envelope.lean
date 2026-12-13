module

public import Mbl.LateTime.Independent

/-!
# Approximation from above at continuity points

A bounded real function on a metric space admits continuous majorants
whose integrals converge whenever its discontinuities form a null set.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped Topology NNReal

namespace Mbl.LateTime

variable {X : Type*} [PseudoMetricSpace X] {f : X → ℝ} {B : ℝ}

private def envelope (f : X → ℝ) (n : ℕ) (x : X) :=
  ⨆ y, f y - (n:ℝ) * dist x y

private lemma envelope_upper (h : ∀ x, ‖f x‖ ≤ B) (n : ℕ) (x y : X) :
    f y - (n:ℝ) * dist x y ≤ B :=
  (sub_le_self _ (by positivity)).trans ((le_abs_self _).trans (by simpa using h y))

private lemma envelope_ge (h : ∀ x, ‖f x‖ ≤ B) (n : ℕ) (x y : X) :
    f y - (n:ℝ) * dist x y ≤ envelope f n x :=
  le_ciSup (show BddAbove (Set.range fun z => f z - (n:ℝ) * dist x z) by
    exact ⟨B, fun _ ⟨z,hz⟩ => hz ▸ envelope_upper h n x z⟩) y

private lemma le_envelope (h : ∀ x, ‖f x‖ ≤ B) (n : ℕ) (x : X) :
    f x ≤ envelope f n x := by simpa using envelope_ge h n x x

private lemma envelope_bound (h : ∀ x, ‖f x‖ ≤ B) (n : ℕ) (x : X) :
    ‖envelope f n x‖ ≤ B := by
  let : Nonempty X := ⟨x⟩
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨(abs_le.mp (by simpa using h x : |f x| ≤ B)).1.trans (le_envelope h n x),
    ciSup_le (envelope_upper h n x)⟩

private lemma envelope_diff (h : ∀ x, ‖f x‖ ≤ B) (n : ℕ) (x y : X) :
    envelope f n x - envelope f n y ≤ (n:ℝ) * dist x y := by
  let : Nonempty X := ⟨x⟩
  apply sub_le_iff_le_add.mpr
  refine ciSup_le fun z => ?_
  have hh := mul_le_mul_of_nonneg_left (dist_triangle y x z) (Nat.cast_nonneg (α := ℝ) n)
  rw [dist_comm y x] at hh
  linarith [envelope_ge h n y z]

private lemma envelope_continuous (h : ∀ x, ‖f x‖ ≤ B) (n : ℕ) :
    Continuous (envelope f n) := by
  suffices LipschitzWith (n:ℝ≥0) (envelope f n) from this.continuous
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
  rw [Real.dist_eq, NNReal.coe_natCast, abs_sub_le_iff]
  exact ⟨envelope_diff h n x y, (dist_comm x y) ▸ envelope_diff h n y x⟩

private lemma envelope_tendsto (h : ∀ x, ‖f x‖ ≤ B) {x : X} (hx : ContinuousAt f x) :
    Tendsto (fun n => envelope f n x) atTop (𝓝 (f x)) := by
  let : Nonempty X := ⟨x⟩
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (le_envelope h n x), ?_⟩
  intro b hb
  obtain ⟨a,ha,hb⟩ := exists_between hb
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp hx (a - f x) (sub_pos.mpr ha)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((B - a) / δ))] with n hn
  apply lt_of_le_of_lt _ hb
  refine ciSup_le fun y => ?_
  by_cases hy : dist y x < δ
  · have hlt := hh hy
    rw [Real.dist_eq] at hlt
    exact (sub_le_self _ (by positivity)).trans
      (by linarith [(le_abs_self _).trans hlt.le])
  rw [dist_comm]
  have hlo := (div_le_iff₀ hδ).mp hn
  have hle := mul_le_mul_of_nonneg_left (le_of_not_gt hy) (Nat.cast_nonneg (α := ℝ) n)
  have hu : f y ≤ B := (le_abs_self _).trans (by simpa using h y)
  linarith

theorem continuous_majorant [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (h : ∀ x, ‖f x‖ ≤ B)
    (hc : ∀ᵐ x ∂μ, ContinuousAt f x) {b : ℝ} (hb : (∫ x, f x ∂μ) < b) :
    ∃ g : X → ℝ, Continuous g ∧ f ≤ g ∧ (∫ x, g x ∂μ) < b := by
  have hh : Tendsto (fun n => ∫ x, envelope f n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun n => (envelope_continuous h n).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ (envelope_bound h n))
      (hc.mono fun _ hx => envelope_tendsto h hx)
  obtain ⟨n,hn⟩ := (hh.eventually (gt_mem_nhds hb)).exists
  exact ⟨envelope f n, envelope_continuous h n, le_envelope h n, hn⟩

end Mbl.LateTime
