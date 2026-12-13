module

public import Kpz.Profile.WaveSquarePassage

/-!
# Products of jointly measured entries

No independence is assumed between entries. Uniform even moments pass to
fixed finite sums and products. This controls the unbounded trace tests in
the physical measurement and in the matrix kernel.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk

variable {X : Type*} [MeasurableSpace X] {μ : ℕ → ProbabilityMeasure X}
  {f g : ℕ → X → ℂ}

def Powers (μ : ℕ → ProbabilityMeasure X) (f : ℕ → X → ℂ) : Prop :=
  (∀ j, Measurable (f j)) ∧ ∀ k : ℕ, ∃ C : ℝ, ∀ᶠ j in atTop,
    Integrable (fun x => ‖f j x‖^(2*k)) (μ j : Measure X) ∧
    (∫ x, ‖f j x‖^(2*k) ∂(μ j : Measure X)) ≤ C

namespace Powers

lemma constant (μ : ℕ → ProbabilityMeasure X) (z : ℂ) :
    Powers μ (fun _ _ => z) := by
  refine ⟨fun _ => measurable_const,fun k => ⟨‖z‖^(2*k),.of_forall fun j => ?_⟩⟩
  exact ⟨integrable_const _,by simp⟩

lemma conjugate (h : Powers μ f) : Powers μ (fun j x => conj (f j x)) := by
  refine ⟨fun j => Complex.continuous_conj.measurable.comp (h.1 j),?_⟩
  simp only [Complex.norm_conj]
  exact h.2

private lemma combine (hf : Powers μ f) (hg : Powers μ g)
    {φ : ℂ → ℂ → ℂ} (hc : Continuous (Function.uncurry φ))
    (hb : ∀ k : ℕ, ∃ (q : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ u v, ‖φ u v‖^(2*k) ≤ C * (‖u‖^(2*q) + ‖v‖^(2*q))) :
    Powers μ (fun j x => φ (f j x) (g j x)) := by
  have hm j : Measurable (fun x => φ (f j x) (g j x)) :=
    hc.measurable.comp ((hf.1 j).prodMk (hg.1 j))
  refine ⟨hm,?_⟩
  intro k
  obtain ⟨q,C,hC,h⟩ := hb k
  obtain ⟨a,ha⟩ := hf.2 q
  obtain ⟨b,hb⟩ := hg.2 q
  refine ⟨C*(a+b),?_⟩
  filter_upwards [ha,hb] with j hj hj'
  have hi := (hj.1.add hj'.1).const_mul C
  have ht : Integrable (fun x => ‖φ (f j x) (g j x)‖^(2*k)) (μ j : Measure X) := by
    refine hi.mono' ((hm j).norm.pow_const _).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact h _ _
  refine ⟨ht,(integral_mono ht hi (fun _ => h _ _)).trans ?_⟩
  simp only [Pi.add_apply,integral_const_mul,integral_add hj.1 hj'.1]
  exact mul_le_mul_of_nonneg_left (add_le_add hj.2 hj'.2) hC

lemma add (hf : Powers μ f) (hg : Powers μ g) :
    Powers μ (fun j x => f j x + g j x) := by
  apply combine (φ := fun u v => u+v) hf hg (continuous_fst.add continuous_snd)
  intro k
  refine ⟨k,2^(2*k),by positivity,?_⟩
  intro u v
  have he : ‖u+v‖ ≤ 2*max ‖u‖ ‖v‖ :=
    (norm_add_le _ _).trans (by rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _))
  refine (pow_le_pow_left₀ (norm_nonneg _) he _).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total ‖u‖ ‖v‖ with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (by positivity)

lemma mul (hf : Powers μ f) (hg : Powers μ g) :
    Powers μ (fun j x => f j x * g j x) := by
  apply combine (φ := fun u v => u*v) hf hg (continuous_fst.mul continuous_snd)
  intro k
  refine ⟨2*k,1,zero_le_one,?_⟩
  intro u v
  rw [norm_mul,mul_pow,one_mul,show 2*(2*k) = 2*k*2 by omega,
    pow_mul ‖u‖ (2*k) 2,pow_mul ‖v‖ (2*k) 2]
  nlinarith [sq_nonneg (‖u‖^(2*k) - ‖v‖^(2*k))]

lemma sum {ι : Type*} (s : Finset ι) {u : ι → ℕ → X → ℂ}
    (h : ∀ i, Powers μ (u i)) :
    Powers μ (fun j x => ∑ i ∈ s, u i j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using constant μ 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

variable [TopologicalSpace X] [BorelSpace X] {ν : ProbabilityMeasure X}

theorem mean (ht : Tendsto μ atTop (𝓝 ν)) {F : X → ℂ} (hc : Continuous F)
    (h : Powers μ (fun _ => F)) :
    Tendsto (fun j => ∫ x, F x ∂(μ j : Measure X)) atTop
      (𝓝 (∫ x, F x ∂(ν : Measure X))) := by
  obtain ⟨C,hC⟩ := h.2 1
  exact weak_complex (C := C) ht hc (hC.mono fun _ h => h.1) (hC.mono fun _ h => h.2)

end Powers

end Kpz.Profile.UniformColour.Certificate.Square.Disk
