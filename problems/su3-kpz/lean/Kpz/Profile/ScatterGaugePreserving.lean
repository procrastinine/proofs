import Kpz.Profile.ScatterGaugeSuffix
import Kpz.Profile.ScatterTranslate
import Kpz.Profile.ScatterHaar

/-!
# Independence after a change of frame

Each plane is rotated by a unitary depending only on the planes to
its right. Averaging over rotations of a single coordinate gives
measure preservation for that step. Induction then preserves the
joint law along the entire word.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace Kpz.Profile.Gauge
open Scatter

variable {d ι : Type} [Fintype d] [DecidableEq d] [Nonempty d] [DecidableEq ι]

lemma productU_continuous (a : ι → RowLabel) (L : List ι) :
    Continuous (Function.uncurry (productU (d := d) a L)) := by
  induction L with
  | nil => exact continuous_const
  | cons i L ih =>
    exact ((rotor_continuous (a i)).comp
      (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))).mul ih

lemma twist_continuous (a : ι → RowLabel) (L : List ι) :
    Continuous (Function.uncurry (twist (d := d) a L)) := by
  refine continuous_pi fun i => ?_
  have hu : Continuous (fun p : ℝ × (ι → Plane d) => (productU a (after i L) p.1 p.2)⁻¹) :=
    (productU_continuous (d := d) a (after i L)).inv
  have hp : Continuous (fun p : ℝ × (ι → Plane d) => p.2 i) :=
    (continuous_apply i).comp continuous_snd
  simp only [Function.uncurry,twist]
  have h := (continuous_rotatePlane (d := d)).comp (hu.prodMk hp)
  simp only [Function.comp_def,Function.uncurry] at h
  exact h

variable [Fintype ι]

lemma productU_ignore (a : ι → RowLabel) {i : ι} {L : List ι} (hi : i ∉ L)
    (s : ℝ) (P : ι → Plane d) (u : unitaryGroup d ℂ) :
    productU a L s (act i u P) = productU a L s P := by
  exact congrArg List.prod (List.map_congr_left fun j hj => by
    rw [act_other (show j ≠ i from fun e => hi (e ▸ hj))])

lemma twist_append_head (a : ι → RowLabel) {i : ι} {L : List ι} (hi : i ∉ L) (s : ℝ) :
    twist (d := d) a (i::L) s =
      twist a L s ∘ (fun P => act i (productU a L s P)⁻¹ P) := by
  funext P j
  by_cases e : j = i
  · subst j
    rw [Function.comp_apply,twist,twist,after,ite_eq_left rfl,after_absent _ hi,
      productU_nil,inv_one,act_apply]
    rw [← rotatePlane_mul,one_mul]
  rw [twist_cons a e,Function.comp_apply,twist,twist,act_other e,
    productU_ignore _ (fun h => hi (after_mem h))]

variable {ν : ι → Measure (Plane d)} [∀ i, IsProbabilityMeasure (ν i)]

private lemma constant_orbit (hν : Invariant ν) (i : ι)
    {f : (ι → Plane d) → ℝ} (hf : Continuous f) :
    (∫ p, ∫ u, f (act i u p) ∂rotationMeasure d ∂Measure.pi ν) =
      (rotationMeasure d).real Set.univ * ∫ p, f p ∂Measure.pi ν := by
  have hi : Integrable (Function.uncurry fun p u => f (act i u p))
      ((Measure.pi ν).prod (rotationMeasure d)) :=
    Coherent.integrable_cont (hf.comp ((act_continuous i).comp
      (continuous_snd.prodMk continuous_fst)))
  rw [integral_integral_swap hi]
  simp_rw [integral_act hν i _ hf]
  rw [integral_const, smul_eq_mul]

lemma act_dependent (hν : Invariant ν) (i : ι)
    {U : (ι → Plane d) → unitaryGroup d ℂ} (hc : Continuous U)
    (hi : ∀ p u, U (act i u p) = U p) :
    MeasurePreserving (fun p => act i (U p) p) (Measure.pi ν) (Measure.pi ν) := by
  have ht : Continuous (fun p => act i (U p) p) :=
    (act_continuous i).comp (hc.prodMk continuous_id)
  refine ⟨ht.measurable,ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_⟩
  rw [integral_map ht.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  apply mul_left_cancel₀ (measureReal_univ_ne_zero (μ := rotationMeasure d))
  have hf : Continuous fun p => f (act i (U p) p) := f.continuous.comp ht
  rw [← constant_orbit hν i hf, ← constant_orbit hν i f.continuous]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  have h := integral_mul_left_eq_self (μ := rotationMeasure d)
    (fun u => f (act i u p)) (U p)
  simp only [hi,act_mul] at h ⊢
  exact h

theorem twist_preserving (hν : Invariant ν) (a : ι → RowLabel) {L : List ι} (hl : L.Nodup)
    (s : ℝ) : MeasurePreserving (twist a L s) (Measure.pi ν) (Measure.pi ν) := by
  induction L with
  | nil =>
    have he : twist (d := d) a [] s = id := by
      funext p i
      rw [twist,after,productU_nil,inv_one]
      apply Subtype.ext
      change (1 : Matrix d d ℂ) * (p i).val * (1 : Matrix d d ℂ)ᴴ = _
      rw [conjTranspose_one,Matrix.mul_one,Matrix.one_mul]
      rfl
    rw [he]
    exact MeasurePreserving.id _
  | cons i L ih =>
    have hi := (List.nodup_cons.mp hl).1
    rw [twist_append_head a hi]
    exact (ih hl.of_cons).comp (act_dependent hν i
      ((productU_continuous a L).comp (continuous_const.prodMk continuous_id)).inv
      (fun p u => by rw [productU_ignore a hi]))

end Kpz.Profile.Gauge
