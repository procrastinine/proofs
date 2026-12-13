import Kpz.Profile.WaveSquareIntervals

/-!
# The quadratic cost of forgetting an input
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Square.Resampling

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]


def energy (μ : Measure X) (f : X → ℂ) := ∫ x, ‖f x‖^2 ∂μ

def mean (μ : Measure X) (f : X × Y → ℂ) (y : Y) := ∫ x, f (x,y) ∂μ

def loss (μ : Measure X) (ν : Measure Y) (f : X × Y → ℂ) :=
  energy (μ.prod ν) f - energy ν (mean μ f)

omit [IsProbabilityMeasure μ] in
lemma energy_integrable {f : X → ℂ} (h : MemLp f 2 μ) :
    Integrable (fun x => ‖f x‖^2) μ :=
  (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma energy_pull {f : X → ℂ} (h : MemLp f 2 μ) {g : Y → X}
    (hg : MeasurePreserving g ν μ) : energy ν (f ∘ g) = energy μ f := by
  have hi := (energy_integrable h).aestronglyMeasurable
  unfold energy
  rw [← hg.map_eq] at hi ⊢
  exact (integral_map hg.aemeasurable hi).symm

lemma energy_sub {f : X → ℂ} (h : MemLp f 2 μ) (b : ℂ) :
    energy μ (fun x => f x - b) =
      energy μ f - 2 * inner ℝ b (∫ x, f x ∂μ) + ‖b‖^2 := by
  have hi := h.integrable (by norm_num)
  have hu := (hi.const_inner (𝕜:=ℝ) b).const_mul (2:ℝ)
  unfold energy
  simp_rw [norm_sub_sq_real,real_inner_comm b (f _)]
  rw [integral_add ((energy_integrable h).sub' hu) (integrable_const _),
    integral_sub (energy_integrable h) hu,integral_const_mul,integral_inner hi,
    integral_const,probReal_univ,one_smul]

lemma centered {f : X → ℂ} (h : MemLp f 2 μ) :
    energy μ (fun x => f x - ∫ t, f t ∂μ) = energy μ f - ‖∫ t, f t ∂μ‖^2 := by
  rw [energy_sub h,real_inner_self_eq_norm_sq]
  ring

lemma jensen {f : X → ℂ} (h : MemLp f 2 μ) :
    ‖∫ t, f t ∂μ‖^2 ≤ energy μ f :=
  sub_nonneg.mp ((centered h).symm.ge.trans' (integral_nonneg fun _ => sq_nonneg _))

variable {g : X × Y → ℂ}

lemma slices (h : MemLp g 2 (μ.prod ν)) :
    ∀ᵐ y ∂ν, MemLp (fun x => g (x,y)) 2 μ := by
  filter_upwards [(h.integrable (by norm_num)).prod_left_ae,
    (energy_integrable h).prod_left_ae] with y hy ht
  exact (memLp_two_iff_integrable_sq_norm hy.aestronglyMeasurable).mpr ht

lemma mean_le (h : MemLp g 2 (μ.prod ν)) :
    MemLp (mean μ g) 2 ν ∧ energy ν (mean μ g) ≤ energy (μ.prod ν) g := by
  have ha := (h.integrable (by norm_num)).integral_prod_right.aestronglyMeasurable
  have hu := (energy_integrable h).integral_prod_right
  have hb : ∀ᵐ y ∂ν, ‖mean μ g y‖^2 ≤ ∫ x, ‖g (x,y)‖^2 ∂μ :=
    (slices h).mono fun _ h => jensen h
  have hi : Integrable (fun y => ‖mean μ g y‖^2) ν :=
    hu.mono' (ha.norm.pow 2) (hb.mono fun y h =>
      (Real.norm_of_nonneg (sq_nonneg _)).le.trans h)
  refine ⟨(memLp_two_iff_integrable_sq_norm ha).mpr hi,?_⟩
  unfold energy
  rw [integral_prod_symm _ (energy_integrable h)]
  exact integral_mono_ae hi hu hb

end Kpz.Profile.UniformColour.Certificate.Square.Resampling
