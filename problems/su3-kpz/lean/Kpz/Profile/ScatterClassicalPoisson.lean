import Kpz.Profile.ScatterActivePoisson
import Kpz.Profile.ScatterMarkedLaw

/-!
# The Poisson law of classical scattering data

The generating functional of the retained points factors over the
heights. At each height its exponent is the integral of the test
increment against the absolute value of the signed Green density.
The sign on the mark is therefore determined by the two continuous
coordinates. Almost surely all rapidities are distinct.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal NNReal

namespace Kpz.Profile.Scatter

lemma distinct_sample {X : Type*} [MeasurableSpace X] {r : ℝ≥0} {ν : Measure X}
    [IsProbabilityMeasure ν] {v : X → ℝ} (hv : Measurable v)
    (h : ∀ a : ℝ, (r:ℝ)*ν.real (v ⁻¹' {a}) = 0) :
    ∀ᵐ s ∂sampleLaw r ν, Function.Injective (sampleMarks v s) := by
  let V := {p : X × X | v p.2 = v p.1}
  have hm : MeasurableSet V :=
    measurableSet_eq_fun (hv.comp measurable_snd) (hv.comp measurable_fst)
  have hp : (r:ℝ)*(ν.prod ν).real V = 0 := by
    have hi := (integrable_const (μ := ν.prod ν) (1:ℝ)).indicator hm
    have he := integral_indicator_const (μ := ν.prod ν) (1:ℝ) hm
    rw [smul_eq_mul,mul_one] at he
    rw [← he,integral_prod _ hi,←integral_const_mul]
    apply integral_eq_zero_of_ae
    filter_upwards with x
    have hx : (fun y => V.indicator (fun _ => (1:ℝ)) (x,y)) =
        (v ⁻¹' {v x}).indicator (fun _ => (1:ℝ)) := rfl
    rw [hx,integral_indicator_const _ (hv (measurableSet_singleton _)),smul_eq_mul,mul_one,h]
    rfl
  have hb := sample_excluded r ν MeasurableSet.empty hm
  rw [measureReal_empty,mul_zero,zero_add,sq,mul_assoc,hp,mul_zero] at hb
  have he : ∀ᵐ s ∂sampleLaw r ν, s ∉ excluded ∅ V := by
    apply ae_iff.mpr
    simpa only [not_not,ofPred_mem_eq] using
      ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm hb measureReal_nonneg))
  filter_upwards [he] with s hs
  intro i j hij
  apply Fin.ext
  by_contra hn
  exact hs (Or.inr ⟨i.val,i.isLt,j.val,j.isLt,hn,hij.symm⟩)

namespace Cell

variable {C : Cutoff} {d : ℕ} {B ε N x t : ℝ} {p : Mark d}

lemma classical_label (he : 0 < ε) (hp : p ∈ under (classicalRate C d ε x t)) :
    p.1.2.1 ∈ Icc ε (2*ε) ∧ (label he p).r = p.1.2.1 ∧
    (p ∈ forward d ↔ 0 < classical C d ε x t p.1.2.1 p.1.2.2) ∧
    (p ∉ forward d ↔ classical C d ε x t p.1.2.1 p.1.2.2 < 0) := by
  have hz : 0 < part p.1.1.2 (classical C d ε x t p.1.2.1 p.1.2.2) :=
    hp.2.1.trans hp.2.2
  have hw : p.1.2.1 ∈ Icc ε (2*ε) := by
    by_contra hn
    rw [classical,continuumWeight_zero C d 0 he hn,continuumWeight_zero C d 1 he hn,
      mul_zero,mul_zero,add_zero,part_zero] at hz
    exact (lt_irrefl _) hz
  refine ⟨hw,?_,?_⟩
  · simp only [label,max_eq_right (show ε/2 ≤ p.1.2.1 by linarith [hw.1]),
      min_eq_right (show p.1.2.1 ≤ 3*ε by linarith [hw.2])]
  change (p.1.1.2 = true ↔ _) ∧ (¬p.1.1.2 = true ↔ _)
  cases hp' : p.1.1.2
  · rw [hp',part] at hz
    simp only [Bool.false_eq_true,↓reduceIte,lt_sup_iff,lt_self_iff_false,or_false,
      neg_pos] at hz
    simp [hz,not_lt.mpr hz.le]
  rw [hp',part] at hz
  simp only [↓reduceIte,lt_sup_iff,lt_self_iff_false,or_false] at hz
  simp [hz,not_lt.mpr hz.le]

private lemma complex_part_sum (f : Bool → ℂ) (z : ℝ) :
    ∑ s : Bool, (part s z : ℂ) * f s = (|z|:ℝ) * f (decide (0 ≤ z)) := by
  by_cases h : 0 ≤ z
  · simp [part,h,abs_of_nonneg h]
  have hx := lt_of_not_ge h
  simp [part,h,abs_of_neg hx,max_eq_right hx.le,max_eq_left (neg_nonneg.mpr hx.le)]

/-- The intensity weighted logarithm of the characteristic functional
for each height. The sign is a deterministic function of the point. -/
def poissonExponent (C : Cutoff) (ε x t : ℝ) (F : Label d → ℂ) (a : Fin (d-1)) :=
  ∫ p : ℝ × ℝ, let b := classical C d ε x t p.1 p.2
    (|b|:ℝ)*(F ((a,decide (0 ≤ b)),p)-1) ∂volume.prod volume

namespace Window

variable (w : Window C d B ε N)
include w

theorem classical_exponent (x t : ℝ) {F : Label d → ℂ}
    (hf : Measurable F) (hu : ∀ y, ‖F y‖ = 1) :
    (∫ y, (classicalRate C d ε x t y:ℂ)*(F y-1) ∂base d) =
      ∑ a, poissonExponent C ε x t F a := by
  have h := w.classical_density x t
  let G (y : Label d) := (classicalRate C d ε x t y : ℂ)*(F y-1)
  have hi : Integrable G (base d) := by
    refine (h.integrable.mul_const 2).mono'
      (h.measurable.complex_ofReal.mul (hf.sub measurable_const)).aestronglyMeasurable
      (.of_forall fun y => ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h.nonneg y)]
    apply mul_le_mul_of_nonneg_left _ (h.nonneg y)
    exact (norm_sub_le _ _).trans_eq (by rw [hu,norm_one]; norm_num)
  have hg := Measure.ae_count_iff.mp hi.prod_right_ae
  change (∫ y, G y ∂base d) = _
  rw [integral_prod _ hi,integral_count,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [←integral_finsetSum Finset.univ (f := fun s p => G ((a,s),p)) (fun s _ => hg (a,s))]
  exact integral_congr_ae (.of_forall fun p =>
    complex_part_sum (fun s => F ((a,s),p)-1) (classical C d ε x t p.1 p.2))

variable [NeZero (d-1)]

theorem classical_generating (x t : ℝ) {F : Label d → ℂ}
    (hf : Measurable F) (hu : ∀ y, ‖F y‖ = 1) :
    let ρ := law d w.bounds.one ε x t
    (∫ s, sampleProduct (retainedFactor (under (classicalRate C d ε x t)) (F ∘ Prod.fst)) s
      ∂sampleLaw ρ.mass ρ.normalize) =
      ∏ a, Complex.exp (poissonExponent C ε x t F a) := by
  dsimp only [law]
  rw [(majorant_density d w.bounds.one ε x t).selected_generating (w.classical_density x t)
    (w.classical_le x t) hf hu,w.classical_exponent x t hf hu,Complex.exp_sum]

theorem distinct_rapidities (x t : ℝ) :
    let ρ := law d w.bounds.one ε x t
    ∀ᵐ s ∂sampleLaw ρ.mass (ρ.normalize : Measure (Mark d)), Function.Injective (sampleMarks rapidity s) := by
  dsimp only
  apply distinct_sample (measurable_rapidity d)
  intro a
  rw [w.rapidity_count x t (measurableSet_singleton a)]
  simp

end Window
end Cell
end Kpz.Profile.Scatter
