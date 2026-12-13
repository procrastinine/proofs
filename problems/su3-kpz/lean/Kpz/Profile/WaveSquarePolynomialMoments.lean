module

public import Kpz.Profile.WaveSquareRotor

/-!
# All finite moments for random multipliers

The norm bound for the continuous symbol controls the operator norm
of its multiplier. In a finite colour matrix one can first bound
the individual entries and then sum their norms.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix.Norms.Operator NNReal

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk

variable {Ω E F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  [NormedAddCommGroup F] {μ : Measure Ω} {f g : Ω → E}

structure PolynomialMoments (μ : Measure Ω) (f : Ω → E) : Prop where
  measurable : AEStronglyMeasurable f μ
  powers : ∀ k : ℕ, Integrable (fun x => ‖f x‖^k) μ

namespace PolynomialMoments

lemma integrable (h : PolynomialMoments μ f) : Integrable f μ := by
  apply (integrable_norm_iff h.measurable).mp
  simpa only [pow_one] using h.powers 1

lemma mono {u : Ω → F} (h : PolynomialMoments μ f) (hu : AEStronglyMeasurable u μ)
    (hb : ∀ᵐ x ∂μ, ‖u x‖ ≤ ‖f x‖) : PolynomialMoments μ u := by
  refine ⟨hu,fun k => (h.powers k).mono' (hu.norm.pow k) ?_⟩
  filter_upwards [hb] with x hx
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) hx _

lemma congr (h : PolynomialMoments μ f) (he : f =ᵐ[μ] g) : PolynomialMoments μ g :=
  h.mono (h.measurable.congr he) (he.mono fun _ he => by rw [he])

lemma norm (h : PolynomialMoments μ f) : PolynomialMoments μ (fun x => ‖f x‖) :=
  h.mono h.measurable.norm (.of_forall fun _ => by simp)

lemma add (h : PolynomialMoments μ f) (k : PolynomialMoments μ g) :
    PolynomialMoments μ (fun x => f x + g x) := by
  have hm : AEStronglyMeasurable (fun x => f x + g x) μ := h.measurable.add k.measurable
  refine ⟨hm,fun p => (((h.powers p).add (k.powers p)).const_mul (2^p)).mono'
    (hm.norm.pow p) ?_⟩
  filter_upwards with x
  rw [Real.norm_of_nonneg (by positivity)]
  have he : ‖f x + g x‖ ≤ 2 * max ‖f x‖ ‖g x‖ := (norm_add_le _ _).trans
    (by rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _))
  refine (pow_le_pow_left₀ (norm_nonneg _) he p).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total ‖f x‖ ‖g x‖ with hx | hx
  · rw [max_eq_right hx]; exact le_add_of_nonneg_left (by positivity)
  rw [max_eq_left hx]; exact le_add_of_nonneg_right (by positivity)

lemma sub (h : PolynomialMoments μ f) (k : PolynomialMoments μ g) :
    PolynomialMoments μ (fun x => f x - g x) := by
  have hk : PolynomialMoments μ (fun x => -g x) :=
    k.mono k.measurable.neg (.of_forall fun _ => (norm_neg _).le)
  simpa only [sub_eq_add_neg] using h.add hk

lemma mul {R : Type*} [NormedRing R] {a b : Ω → R}
    (h : PolynomialMoments μ a) (k : PolynomialMoments μ b) :
    PolynomialMoments μ (fun x => a x * b x) := by
  have hm : AEStronglyMeasurable (fun x => a x * b x) μ := h.measurable.mul k.measurable
  refine ⟨hm,fun p => ((h.powers (p*2)).add (k.powers (p*2))).mono' (hm.norm.pow p) ?_⟩
  filter_upwards with x
  rw [Real.norm_of_nonneg (by positivity)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_mul_le (a x) (b x)) p).trans ?_
  rw [mul_pow,Pi.add_apply,pow_mul,pow_mul]
  nlinarith [sq_nonneg (‖a x‖^p - ‖b x‖^p)]

variable [IsFiniteMeasure μ]

lemma constant (μ : Measure Ω) [IsFiniteMeasure μ] (e : E) :
    PolynomialMoments μ (fun _ => e) :=
  ⟨aestronglyMeasurable_const,fun _ => integrable_const _⟩

lemma sum {ι : Type*} (s : Finset ι) {u : ι → Ω → E}
    (h : ∀ i, PolynomialMoments μ (u i)) :
    PolynomialMoments μ (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using constant μ (0:E)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

lemma matrix {m n : Type*} [Fintype m] [Fintype n]
    {A : Ω → Matrix m n E} (ha : AEStronglyMeasurable A μ)
    (h : ∀ i j, PolynomialMoments μ (fun x => A x i j)) : PolynomialMoments μ A := by
  refine (sum Finset.univ (fun i => sum Finset.univ
    (fun j => (h i j).norm))).mono ha ?_
  filter_upwards with x
  rw [Matrix.linfty_opNorm_def,Real.norm_of_nonneg (by positivity)]
  simp only [← coe_nnNorm,← NNReal.coe_sum,NNReal.coe_le_coe]
  refine Finset.sup_le fun i hi => ?_
  exact Finset.single_le_sum (f := fun i => ∑ j, ‖A x i j‖₊) (fun _ _ => bot_le) hi

lemma ward {R : Type*} [NormedRing R] {a : Ω → R}
    (h : PolynomialMoments μ a) : Cauchy.Moments a μ :=
  ⟨h.integrable,h.powers 3,((constant μ (1:R)).sub h).powers 3⟩

end PolynomialMoments

end Kpz.Profile.UniformColour.Certificate.Square.Disk
