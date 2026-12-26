import Kpz.ThermalPressure.JointAdjoint
import Kpz.ThermalPressure.JointPaired
import Kpz.ThermalPressure.RowUnit

/-!
# Words of rows on the cyclic coordinates

In the spectral coordinates of the charge, a product of rows acts by the
product of their phases, and the adjoint rows by the conjugate phases.
Overlaps become integrals of these products against the spectral law.
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut
open scoped Topology BigOperators

open Metric Set
open scoped ComplexConjugate

namespace Kpz.ThermalPressure

open scoped InnerProductSpace
open ThermalTransport

namespace Joint

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type*} {R : ι → H →L[ℂ] H} {E : Equilibrium H}
  {ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} {e : H}

variable [MeasurableSpace X] [BorelSpace X]

variable {r : ℝ → ι} {b : ℝ → cyclicSpace ρ e}
    {A : Model E R ρ} {D : Transform ρ e}

namespace Continuation
variable (P : Continuation A D r b)

/-- A real row acts on the coordinates of any vector by its phase. -/
lemma coeff_apply (v : H) (u : ℝ) :
    ∀ᵐ x ∂cyclicLaw ρ e, coeff D (R (r u) v) x = P.F x u * coeff D v x := by
  rw [← A.action]
  filter_upwards [coeff_mul D v (A.row (r u)),P.real u] with x hx hr
  rw [hx,hr]

end Continuation

/-- An overlap with a vector of the cyclic space is the integral of the coordinates. -/
lemma inner_integral (D : Transform ρ e) (a : H) {c : H} (hc : c ∈ cyclicSpace ρ e) :
    ⟪a,c⟫_ℂ = ∫ x, conj (coeff D a x) * coeff D c x ∂cyclicLaw ρ e := by
  rw [← inner_coeff D a hc,MeasureTheory.L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [RCLike.inner_apply,mul_comm]

/-- The tested imaginary part of a product of two bounded phases, under a bounded density, is
the imaginary part of an overlap: the first factor, the test and the density belong to one
vector, the second factor to the other. -/
lemma entry_inner (he : ‖e‖ = 1) (D : Transform ρ e) {ψ : X → NNReal} (hψ : Measurable ψ)
    (hψ₁ : ∀ x, ψ x ≤ 1) (Z : Profile.Cut.Jet.Test X) {f φ : X → ℂ} (hf : Measurable f)
    (hf₁ : ∀ x, ‖f x‖ ≤ 1) (hφ : Measurable φ) (hφ₁ : ∀ x, ‖φ x‖ ≤ 1) {a c : H}
    (hc : c ∈ cyclicSpace ρ e)
    (ha : coeff D a =ᵐ[cyclicLaw ρ e] fun x => ((ψ x : ℝ) : ℂ) * ((Z.z x : ℂ) * conj (f x)))
    (hcφ : coeff D c =ᵐ[cyclicLaw ρ e] φ) :
    RowSum.entry ((cyclicLaw ρ e).withDensity (fun x => ψ x)) Z (fun x => f x * φ x) =
      (⟪a,c⟫_ℂ).im := by
  let : IsProbabilityMeasure (cyclicLaw ρ e) := cyclicLaw_probability ρ e he
  have hm : Measurable fun x => ((ψ x : ℝ) : ℂ) * ((Z.z x : ℂ) * (f x * φ x)) :=
    (Complex.measurable_ofReal.comp (measurable_subtype_coe.comp hψ)).mul
      ((Complex.measurable_ofReal.comp Z.measurable).mul (hf.mul hφ))
  have hb (x : X) : ‖((ψ x : ℝ) : ℂ) * ((Z.z x : ℂ) * (f x * φ x))‖ ≤ 1 := by
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,NNReal.abs_eq]
    have h₁ : ‖f x‖ * ‖φ x‖ ≤ 1 :=
      (mul_le_mul (hf₁ x) (hφ₁ x) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have h₂ : |Z.z x| * (‖f x‖ * ‖φ x‖) ≤ 1 :=
      (mul_le_mul (Z.bound x) h₁ (by positivity) zero_le_one).trans_eq (one_mul 1)
    have h₃ : (ψ x : ℝ) ≤ 1 := by exact_mod_cast hψ₁ x
    exact (mul_le_mul h₃ h₂ (by positivity) zero_le_one).trans_eq (one_mul 1)
  have hi : Integrable (fun x => ((ψ x : ℝ) : ℂ) * ((Z.z x : ℂ) * (f x * φ x)))
      (cyclicLaw ρ e) :=
    (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (Eventually.of_forall fun x => hb x)
  rw [inner_integral D a hc]
  have h₁ : ∫ x, conj (coeff D a x) * coeff D c x ∂cyclicLaw ρ e =
      ∫ x, ((ψ x : ℝ) : ℂ) * ((Z.z x : ℂ) * (f x * φ x)) ∂cyclicLaw ρ e := by
    refine integral_congr_ae ?_
    filter_upwards [ha,hcφ] with x hx hy
    rw [hx,hy,map_mul,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,Complex.conj_conj]
    ring
  rw [h₁]
  have h₂ := integral_im hi
  rw [RCLike.im_eq_complex_im] at h₂
  rw [← h₂]
  unfold RowSum.entry
  rw [integral_withDensity_eq_integral_smul hψ]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change (ψ x : ℝ) * (Z.z x * (f x * φ x).im) = RCLike.im (((ψ x : ℝ) : ℂ) * ((Z.z x : ℂ) * (f x * φ x)))
  rw [RCLike.im_eq_complex_im,Complex.im_ofReal_mul,Complex.im_ofReal_mul]

namespace RowFamily
variable {d : ℕ} {F : RowFamily E e d} (A : Model E F.operators ρ) (D : Transform ρ e)

/-- The product of the rows over a list of labels. -/
def word (F : RowFamily E e d) (l : List (RowIndex d × ℝ)) : H →L[ℂ] H :=
  (l.map fun a => F.R a.1 a.2).prod

/-- The product of the phases over a list of labels. -/
def phases (l : List (RowIndex d × ℝ)) (x : X) : ℂ :=
  (l.map fun a => (extend A D a.1).F x a.2).prod

lemma coeff_word (l : List (RowIndex d × ℝ)) (v : H) :
    ∀ᵐ x ∂cyclicLaw ρ e, coeff D (F.word l v) x = phases A D l x * coeff D v x := by
  induction l with
  | nil =>
    refine Eventually.of_forall fun x => ?_
    simp [word,phases]
  | cons a l ih =>
    have h := (extend A D a.1).coeff_apply (F.word l v) a.2
    filter_upwards [h,ih] with x hx hl
    change coeff D (F.R a.1 a.2 (F.word l v)) x = _
    rw [show F.R a.1 a.2 = F.operators (a.1,a.2) from rfl]
    rw [hx,hl,phases,phases,List.map_cons,List.prod_cons]
    ring

lemma coeff_word_adjoint (l : List (RowIndex d × ℝ)) (v : H) :
    ∀ᵐ x ∂cyclicLaw ρ e, coeff D ((F.word l).adjoint v) x =
      conj (phases A D l x) * coeff D v x := by
  induction l generalizing v with
  | nil =>
    refine Eventually.of_forall fun x => ?_
    have h : (F.word []).adjoint = ContinuousLinearMap.id ℂ H := by
      rw [word,List.map_nil,List.prod_nil]
      exact ContinuousLinearMap.adjoint_id
    simp [h,phases]
  | cons a l ih =>
    have he : (F.word (a :: l)).adjoint v = (F.word l).adjoint ((F.R a.1 a.2).adjoint v) := by
      rw [word,List.map_cons,List.prod_cons,← word]
      change (F.R a.1 a.2 * F.word l).adjoint v = _
      rw [ContinuousLinearMap.mul_def,ContinuousLinearMap.adjoint_comp]
      rfl
    have h := (extend A D a.1).coeff_adjoint ((F.R a.1 a.2).adjoint v) a.2
    have h' := (extend A D a.1).coeff_adjoint v a.2
    filter_upwards [ih ((F.R a.1 a.2).adjoint v),h'] with x hx hr
    rw [he,hx]
    change _ * coeff D ((F.operators (a.1,a.2)).adjoint v) x = _
    rw [hr,phases,phases,List.map_cons,List.prod_cons,map_mul]
    ring

end RowFamily

end Joint

end Kpz.ThermalPressure
