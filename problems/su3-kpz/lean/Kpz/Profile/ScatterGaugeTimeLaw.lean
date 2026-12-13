import Kpz.Profile.ScatterGaugeShearedTime

/-!
# The Poisson intensity for a moving temporal list

Each point specifies a scale, a height and a continuum width and
rapidity. Signs are read from the unsheared density. The intensity is
independent of the lattice scale, shear and spectral representation.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Shear
open Scatter Scatter.Cell Cut Contact Contact.Scales Optical

variable {d n m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η N M T u x t k s B : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
  {C : Cutoff} {a : Fin (d-1)} {p : Place}
  {e : Fin m → ℝ} {i : Fin m}

abbrev Point (d m : ℕ) := (Fin m × Fin (d-1)) × Place

def background (d m : ℕ) : Measure (Point d m) :=
  Measure.count.prod (volume.restrict upper)

def intensity (C : Cutoff) (d : ℕ) (e : Fin m → ℝ) (x : Point d m) :=
  |source C d (e x.1.1) x.2| / (m*e x.1.1^3)

lemma source_supported (hn : source C d ε p ≠ 0) : p ∈ core ∧ p ∈ retained ε := by
  have hh : p ∈ retained ε := by
    by_contra h
    exact hn (indicator_of_notMem h _)
  unfold source at hn
  rw [indicator_of_mem hh] at hn
  exact ⟨support hn,hh⟩

lemma source_integrable (C : Cutoff) (d : ℕ) [NeZero d] (ε : ℝ) :
    IntegrableOn (source C d ε) upper :=
  (unit_integrable C d).indicator (measurableSet_le (by fun_prop) measurable_const)

lemma intensity_nonneg (C : Cutoff) (d : ℕ) (f : Family e η) (x : Point d m) :
    0 ≤ intensity C d e x := by
  have h := f.pos x.1.1
  unfold intensity
  positivity

lemma intensity_measurable (C : Cutoff) (d : ℕ) [NeZero d] (e : Fin m → ℝ) :
    Measurable (intensity C d e) :=
  measurable_from_prod_countable_right fun j =>
    (source_measurable C d (e j.1)).abs.div_const (m*e j.1^3)

lemma intensity_integrable (C : Cutoff) (d : ℕ) [NeZero d] (e : Fin m → ℝ) :
    Integrable (intensity C d e) (background d m) := by
  apply (integrable_prod_iff (intensity_measurable C d e).aestronglyMeasurable).mpr
  exact ⟨.of_forall fun j => (source_integrable C d (e j.1)).abs.div_const (m*e j.1^3),
    Integrable.of_finite⟩

def timeLaw (C : Cutoff) (d : ℕ) [NeZero d] (f : Family e η) : FiniteMeasure (Point d m) :=
  ⟨(background d m).withDensity (fun x => ENNReal.ofReal (intensity C d e x)),
    isFiniteMeasure_withDensity ((lintegral_ofReal_ne_top_iff_integrable
      (intensity_measurable C d e).aestronglyMeasurable
      (.of_forall (intensity_nonneg C d f))).mpr (intensity_integrable C d e))⟩

variable [NeZero (d-1)] [NeZero m]

theorem timeLaw_integral (C : Cutoff) (d : ℕ) [NeZero d] [NeZero (d-1)] (f : Family e η)
    {g : Point d m → ℝ} (hg : Measurable g) {L : ℝ} (hL : ∀ x, |g x| ≤ L) :
    let ρ := timeLaw C d f
    (ρ.mass:ℝ)*(∫ x, g x ∂(ρ.normalize:Measure (Point d m))) =
      ∑ i, ∑ a : Fin (d-1), (∫ p in upper, |source C d (e i) p| *g ((i,a),p))/(m*e i^3) := by
  intro ρ
  rw [mass_normalize_integral]
  change (∫ x, g x ∂(background d m).withDensity
    (fun x => ENNReal.ofReal (intensity C d e x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (intensity_measurable C d e).ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (intensity_nonneg C d f _),smul_eq_mul]
  have hi : Integrable (fun x => intensity C d e x*g x) (background d m) := by
    refine ((intensity_integrable C d e).mul_const L).mono'
      ((intensity_measurable C d e).mul hg).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (intensity_nonneg C d f x)]
    exact mul_le_mul_of_nonneg_left (hL x) (intensity_nonneg C d f x)
  unfold background at hi ⊢
  rw [integral_prod _ hi,integral_count,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  simp only [intensity,div_mul_eq_mul_div,integral_div]

end Kpz.Profile.Gauge.Shear
