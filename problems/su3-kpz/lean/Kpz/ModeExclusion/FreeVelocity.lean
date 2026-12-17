import Kpz.ModeExclusion.FreeMeasure

/-!
# Flux of a single static vector

Under free transport with speed w, a nonzero static projection ψ
has the velocity measure obtained by pushing forward |ψ|² times
the mark measure. Absolute continuity of the speed distribution
passes to this measure without computing ψ explicitly.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion


open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w : Ω → ℝ}

def velocity (w : Ω → ℝ) (ψ : Lp ℝ 2 μ) : Measure ℝ :=
  Measure.map w (μ.withDensity fun x => ENNReal.ofReal (ψ x ^ 2))

instance velocity_finite (w : Ω → ℝ) (ψ : Lp ℝ 2 μ) : IsFiniteMeasure (velocity w ψ) := by
  let _ : IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (ψ x ^ 2)) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact (Lp.memLp ψ).integrable_sq.lintegral_lt_top
  unfold velocity
  infer_instance

theorem velocity_ac (hw : Measurable w) (hd : μ.map w ≪ volume) (ψ : Lp ℝ 2 μ) :
    velocity w ψ ≪ volume :=
  ((withDensity_absolutelyContinuous μ _).map hw).trans hd

theorem integral_velocity (hw : Measurable w) (ψ : Lp ℝ 2 μ) {g : ℝ → ℝ} (hm : Measurable g) :
    (∫ v, g v ∂velocity w ψ) = ∫ x, ψ x ^ 2 * g (w x) ∂μ := by
  have hp := (Lp.stronglyMeasurable ψ).measurable
  rw [velocity,integral_map hw.aemeasurable hm.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]

theorem velocity_mass (hw : Measurable w) (ψ : Lp ℝ 2 μ) :
    (velocity w ψ).real Set.univ = ‖ψ‖^2 := by
  have h := integral_velocity hw ψ (measurable_const (a:=(1:ℝ)))
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simpa [real_inner_comm,Real.inner_apply, pow_two] using h

theorem velocity_nonzero (hw : Measurable w) {ψ : Lp ℝ 2 μ} (hp : ψ ≠ 0) :
    velocity w ψ ≠ 0 := by
  intro hz
  have h := velocity_mass hw ψ
  simp [hz] at h
  exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)) h.symm

def overlap (x : ℝ) : ℝ := max (1-|x|) 0

theorem overlap_continuous : Continuous overlap := by unfold overlap; fun_prop

lemma overlap_volume (x y : ℝ) : volume.real (Set.Icc x (x+1) ∩ Set.Icc y (y+1)) =
    overlap (x-y) := by
  rw [Set.Icc_inter_Icc,Real.volume_real_Icc,overlap]
  congr 1
  change min (x+1) (y+1) - max x y = _
  rcases le_total x y with h | h
  · rw [min_eq_left (by linarith),max_eq_right h,abs_of_nonpos (by linarith)]
    ring
  · rw [min_eq_right (by linarith),max_eq_left h,abs_of_nonneg (by linarith)]
    ring

theorem overlap_signal (hw : Measurable w) (hd : μ.map w ≪ volume)
    {ψ : Lp ℝ 2 μ} (hp : ψ ≠ 0) :
    ∃ S : Set ℝ, volume S ≠ 0 ∧ ∀ v ∈ S, ∃ b : ℝ, 0 < b ∧
      ∀ j : ℕ, b*(1/((j:ℝ)+1)) ≤ freeLag (velocity w ψ) overlap v j :=
  free_signal (velocity_ac hw hd ψ) (velocity_nonzero hw hp) overlap_continuous.measurable
    overlap_continuous.continuousAt (by simp [overlap]) (fun _ => le_max_right _ _)
    (M:=1) (fun x => max_le (sub_le_self _ (abs_nonneg _)) zero_le_one)

end Kpz.ModeExclusion
