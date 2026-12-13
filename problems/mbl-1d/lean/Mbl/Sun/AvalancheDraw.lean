module

public import Mbl.Sun.AvalancheStep
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# A spin added after a random choice of Hamiltonian and coupling

A past can contain arbitrary auxiliary randomness. The Hamiltonian and
the coupling must be functions of this past. The density bound concerns
the conditional law of the new field, whereas the bound on the size
of the coupling is unconditional.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun.Avalanche

open Matrix Mbl.Memory MeasureTheory ProbabilityTheory Filter
open scoped Matrix.Norms.L2Operator

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A past variable p determines the matrices. The joint law of p and
the field is obtained by drawing p first and then using the kernel K. -/
structure Draw (μ : Measure Ω) (H : Ω → Matrix ι ι ℂ)
    (W : Ω → Matrix (ι × Bool) (ι × Bool) ℂ) (y : Ω → ℝ) (ρ B : ℝ) : Prop where
  field : Measurable y
  density : 0 ≤ ρ
  finite : Integrable (fun x => hsSq (W x)) μ
  mean : (∫ x, hsSq (W x) ∂μ) ≤ B
  past : ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (p : Ω → Ξ)
      (A : Ξ → Matrix ι ι ℂ) (V : Ξ → Matrix (ι × Bool) (ι × Bool) ℂ) (K : Kernel Ξ ℝ),
    Measurable p ∧ StronglyMeasurable A ∧ StronglyMeasurable V ∧
    (∀ x, (A x).IsHermitian) ∧ (∀ x, Reverses (V x)) ∧
    H = A ∘ p ∧ W = V ∘ p ∧ IsMarkovKernel K ∧
    (∀ᵐ a ∂μ.map p, BoundedDensity (K a) ρ) ∧
    μ.map (fun x => (p x, y x)) = μ.map p ⊗ₘ K

namespace Draw

variable {μ : Measure Ω} {H : Ω → Matrix ι ι ℂ}
    {W : Ω → Matrix (ι × Bool) (ι × Bool) ℂ} {y : Ω → ℝ} {ρ B r w : ℝ}

lemma herm (h : Draw μ H W y ρ B) (x : Ω) : (H x).IsHermitian := by
  obtain ⟨_,_,p,A,_,_,_,_,_,ha,_,rfl,_⟩ := h.past
  exact ha (p x)

lemma reverses (h : Draw μ H W y ρ B) (x : Ω) : Reverses (W x) := by
  obtain ⟨_,_,p,_,V,_,_,_,_,_,hv,_,rfl,_⟩ := h.past
  exact hv (p x)

lemma measurable_old (h : Draw μ H W y ρ B) : StronglyMeasurable H := by
  obtain ⟨_,_,p,A,_,_,hp,ha,_,_,_,rfl,_⟩ := h.past
  exact ha.comp_measurable hp

lemma measurable_interaction (h : Draw μ H W y ρ B) : StronglyMeasurable W := by
  obtain ⟨_,_,p,_,V,_,hp,_,hv,_,_,_,rfl,_⟩ := h.past
  exact hv.comp_measurable hp

omit [Fintype ι] in
private lemma measurable_growth (ha : StronglyMeasurable H) (hv : StronglyMeasurable W)
    (hy : Measurable y) : StronglyMeasurable (fun x => grow (H x) (W x) (y x)) :=
  ((History.extend_continuous.comp_stronglyMeasurable ha).add hv).add
    ((Complex.continuous_ofReal.comp_stronglyMeasurable hy.stronglyMeasurable).smul
      stronglyMeasurable_const)

lemma measurable_new (h : Draw μ H W y ρ B) :
    StronglyMeasurable (fun x => grow (H x) (W x) (y x)) :=
  measurable_growth h.measurable_old h.measurable_interaction h.field

lemma measurable_rise (h : Draw μ H W y ρ B) (hr : 0 < r) (hw : 0 < w) :
    Measurable (fun x => rise (fun _ => H x) (grow (H x) (W x) (y x)) r w) :=
  rise_measurable (A := fun _ => H) (fun _ => h.measurable_old) (fun _ => h.herm)
    h.measurable_new (fun x => grow_hermitian (h.herm x) (h.reverses x) (y x)) hr hw

lemma nonzero (h : Draw μ H W y ρ B) : ∀ᵐ x ∂μ, y x ≠ 0 := by
  obtain ⟨Ξ,_,p,_,_,K,hp,_,_,_,_,_,_,hK,hρ,hl⟩ := h.past
  refine ae_of_ae_map (μ := μ) (p := fun z : Ξ × ℝ => z.2 ≠ 0)
    (hp.prodMk h.field).aemeasurable ?_
  rw [hl]
  refine Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun measurable_snd measurable_const).compl
    (hρ.mono fun a ha => ?_)
  rw [ae_iff]
  simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
  exact le_zero_iff.mp ((ha.2 {0}).trans (by simp))

variable [Nonempty ι] [IsProbabilityMeasure μ]

theorem average (h : Draw μ H W y ρ B) (hw : 0 < w) (hle : w ≤ r) :
    (∫ x, (rise (fun _ => H x) (grow (H x) (W x) (y x)) r w)^2 ∂μ) ≤
      4 * Real.pi * ρ / w * B + 4 * Fintype.card (ι × Bool) * (ρ*w) := by
  have hi := h.finite
  have hb := h.mean
  have hn := h.density
  obtain ⟨Ξ,_,p,A,V,K,hp,ha,hv,hh,hr,rfl,rfl,hK,hρ,hl⟩ := h.past
  let F (z : Ξ × ℝ) := (rise (fun _ => A z.1) (grow (A z.1) (V z.1) z.2) r w)^2
  have hm : Measurable F :=
    (rise_measurable (A := fun _ (z : Ξ × ℝ) => A z.1)
      (fun _ => ha.comp_measurable measurable_fst) (fun _ z => hh z.1)
      (measurable_growth (ha.comp_measurable measurable_fst)
        (hv.comp_measurable measurable_fst) measurable_snd)
      (fun z => grow_hermitian (hh z.1) (hr z.1) z.2) (hw.trans_le hle) hw).pow_const 2
  have hf : Integrable F (μ.map p ⊗ₘ K) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun z => by
      unfold F
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (rise_nonneg _ _ _ _) (rise_le_one (fun _ => hh z.1)
        (grow_hermitian (hh z.1) (hr z.1) z.2) (hw.trans_le hle) hw))
  have hprice : StronglyMeasurable (fun a => price ρ w (V a)) :=
    (stronglyMeasurable_const.mul (continuous_hsSq.comp_stronglyMeasurable hv)).add
      stronglyMeasurable_const
  have hpi : Integrable (fun a => price ρ w (V a)) (μ.map p) :=
    (integrable_map_measure hprice.aestronglyMeasurable hp.aemeasurable).mpr
      ((hi.const_mul _).add (integrable_const _))
  change (∫ x, F (p x,y x) ∂μ) ≤ _
  rw [← integral_map (hp.prodMk h.field).aemeasurable hm.aestronglyMeasurable, hl,
    Measure.integral_compProd hf]
  refine (integral_mono_of_nonneg (Eventually.of_forall fun a =>
    integral_nonneg (fun t => sq_nonneg _)) hpi ?_).trans ?_
  · filter_upwards [hρ] with a ha'
    have hu := rise_average (D := fun _ => A a) (fun _ => hh a) (hr a) ha' hw hle
    simp only [join_same] at hu
    exact hu
  rw [integral_map hp.aemeasurable hprice.aestronglyMeasurable]
  unfold price
  simp only [Function.comp_apply] at hi hb
  rw [integral_add (hi.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left hb (by positivity)) le_rfl

end Draw

end Mbl.Sun.Avalanche
