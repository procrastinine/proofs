import Kpz.Headline.TraceMixed
import Kpz.Profile.ScatterGaugeDyadicVector

/-!
# Two Poisson averages at neighbouring widths

A simultaneous test of two signed windows computes a norm of their
phase difference. The quantized comparison bounds this norm uniformly
at adjacent scales, including arbitrarily small widths.
-/

noncomputable section

open Real Matrix Filter MeasureTheory Set
open scoped Topology ComplexConjugate NNReal

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock Kpz.Profile.UniformColour.Certificate.Clock.Data
open Kpz.Profile.Gauge

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [Nonempty X]
  {D : Cut Ω} {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℂ}
  {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ}
  {u v : SignedLaw X} {A P T A' P' T' : Ω → ℝ}


open Kpz.Profile.Cut.JointRows

variable [NeZero d] [NeZero (d-1)] {C : Cutoff} {B e N x t : ℝ}

def reading (C : Cutoff) (F : Ω → Fin (d-1) → ℝ × ℝ → ℂ) (e x t : ℝ) (y : Ω) :=
  x*coordinate (stripWeight C d 0) F e y + t*coordinate (stripWeight C d 1) F e y

def chargeLoss (C : Cutoff) (F : Ω → Fin (d-1) → ℝ × ℝ → ℂ) (e x t : ℝ) :=
  damping (stripWeight C d 0) (stripWeight C d 1) F (-x) e t

def strip (hm : ∀ i, Measurable (fun z : Ω × (ℝ × ℝ) => F z.1 i z.2))
    (hu : ∀ y i z, ‖F y i z‖ = 1) (w : Cell.Window C d B e N) (x t : ℝ) :
    Measurement (windowLaw C d w.bounds.one w.positive x t) F
      (chargeLoss C F e x t) 0 (reading C F e x t) := by
  let A := under (classicalRate C d e x t)
  have hA := under_measurable (w.classical_density x t).measurable
  refine ⟨(fun z => z.1.1.1),retained F A,measurable_height d,measurable_width d w.positive,
    measurable_rapidity d,hA,measurable_forward d,?_,fun _ => rfl,?_,
    retained_measurable hm hA,retained_unit hu A,?_,?_,?_,?_⟩
  · intro z
    exact (slab_bounds w.positive w.small (label_in_slab w.positive z)).2
  · intro a
    change ((law d w.bounds.one e x t).mass:ℝ) *
      ((law d w.bounds.one e x t).normalize : Measure (Cell.Mark d)).real (rapidity ⁻¹' {a}) = 0
    rw [w.rapidity_count x t (measurableSet_singleton a)]
    simp
  · intro z hz y
    exact retainedFactor_omit _ hz
  · intro z hz hp y
    have hs : z.1.1.2 = true := hp
    change z ∈ A at hz
    change retained F A y z = F y z.1.1.1 ((label w.positive z).r,(label w.positive z).v)
    rw [retained,retainedFactor_eq _ hz,(classical_label w.positive hz).2.1]
    simp [Function.comp_apply,oriented,hs,show (label w.positive z).v = z.1.2.2 from rfl]
  · intro z hz hp y
    have hs : z.1.1.2 ≠ true := hp
    change z ∈ A at hz
    change retained F A y z = conj (F y z.1.1.1 ((label w.positive z).r,(label w.positive z).v))
    rw [retained,retainedFactor_eq _ hz,(classical_label w.positive hz).2.1]
    simp [Function.comp_apply,oriented,hs,show (label w.positive z).v = z.1.2.2 from rfl]
  intro y
  have hF : Measurable (oriented (F y)) :=
    (oriented_measurable hm).comp measurable_prodMk_left
  refine (w.classical_generating x t hF (oriented_unit hu y)).trans ?_
  have hi : Integrable (stripWeight C d 0 e) (volume.prod volume) := by
    simpa using (weights w).integrable (-1) 0
  have hj : Integrable (stripWeight C d 1 e) (volume.prod volume) := by
    simpa using (weights w).integrable 0 1
  have hr := signed_exponent (F := F y) hi hj (fun i => (hm i).comp measurable_prodMk_left)
    (hu y) (-x) t
  rw [show (0:Ω → ℝ) y = 0 from rfl,Complex.ofReal_zero,sub_zero]
  unfold chargeLoss Clock.Data.damping reading coordinate
  simp only [neg_neg,neg_mul,Complex.ofReal_neg,sub_neg_eq_add,Complex.ofReal_add] at hr ⊢
  rw [add_comm ((t*meanPhase _ _ _ : ℝ):ℂ)] at hr
  exact hr

omit [NeZero d] [NeZero (d-1)] [MeasurableSpace Ω] in
lemma reading_neg (C : Cutoff) (F : Ω → Fin (d-1) → ℝ × ℝ → ℂ) (e x t : ℝ) :
    reading C F e (-x) (-t) = -reading C F e x t := by
  funext y
  simp [reading]
  ring

omit [NeZero (d-1)] in
lemma coordinate_measurable (hm : ∀ i, Measurable (fun z : Ω × (ℝ × ℝ) => F z.1 i z.2))
    (he : 0 < e) (C : Cutoff) (j : Fin 2) :
    Measurable (coordinate (stripWeight C d j) F e) := by
  refine Finset.measurable_sum (f := fun i y => ∫ z, stripWeight C d j e z * (F y i z).im ∂volume.prod volume)
    Finset.univ ?_
  intro i _
  have hw : Measurable (stripWeight C d j e) :=
    measurable_continuumWeight C (NeZero.one_le : 1 ≤ d) j he
  have hv : Measurable (fun z : Ω × (ℝ × ℝ) =>
      stripWeight C d j e z.2 * (F z.1 i z.2).im) :=
    (hw.comp measurable_snd).mul (Complex.continuous_im.measurable.comp (hm i))
  exact hv.stronglyMeasurable.integral_prod_right'.measurable

omit [NeZero (d-1)] in
lemma reading_measurable (hm : ∀ i, Measurable (fun z : Ω × (ℝ × ℝ) => F z.1 i z.2))
    (he : 0 < e) (C : Cutoff) (x t : ℝ) : Measurable (reading C F e x t) :=
  (measurable_const.mul (coordinate_measurable hm he C 0)).add
    (measurable_const.mul (coordinate_measurable hm he C 1))

lemma chord_le_damped {a p q : ℝ} (ha : 0 ≤ a) :
    ‖UniformColour.phase p - UniformColour.phase q‖^2 ≤ 2*damped a 0 (p-q) := by
  rw [chord,damped,zero_sub,cos_neg]
  have hu := exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  rcases le_total 0 (cos (p-q)) with h|h
  · linarith only [cos_le_one (p-q),mul_le_of_le_one_left h hu]
  linarith only [neg_one_le_cos (p-q),mul_nonpos_of_nonneg_of_nonpos (exp_pos (-a)).le h]

def oscillation (C : Cutoff) (F : Ω → Fin (d-1) → ℝ × ℝ → ℂ) (e x t : ℝ) :=
  UniformColour.phase ∘ reading C F e x t

omit [NeZero (d-1)] in
lemma oscillation_measurable (hm : ∀ i, Measurable (fun z : Ω × (ℝ × ℝ) => F z.1 i z.2))
    (he : 0 < e) (C : Cutoff) (x t : ℝ) : Measurable (oscillation C F e x t) := by
  have hf : Continuous UniformColour.phase := by unfold UniformColour.phase; fun_prop
  exact hf.measurable.comp (reading_measurable hm he C x t)

theorem Isometry.adjacent_cost [SFinite D.ν] (h : Isometry D F Q)
    (hm : ∀ i, Measurable (fun z : Ω × (ℝ × ℝ) => F z.1 i z.2))
    (hu : ∀ y i z, ‖F y i z‖ = 1) {f : ℝ} (w : Cell.Window C d B e N)
    (w' : Cell.Window C d B f N) (x t : ℝ) :
    MemLp (oscillation C F e x t - oscillation C F f x t) 2 D.ν ∧
    lpNorm (oscillation C F e x t - oscillation C F f x t) 2 D.ν ^ 2 ≤
      4*continuumCost Q w.bounds w.positive w'.positive x t := by
  let U := strip hm hu w x t
  let V := strip hm hu w' (-x) (-t)
  obtain ⟨L⟩ := (U.both V).lists h
  obtain ⟨ha,hi,hv⟩ := L.average
  simp only [reading_neg,Pi.add_apply,Pi.neg_apply,Pi.zero_apply,zero_add,
    ←sub_eq_add_neg] at hi hv
  have hf : AEStronglyMeasurable (oscillation C F e x t - oscillation C F f x t) D.ν :=
    ((oscillation_measurable hm w.positive C x t).sub
      (oscillation_measurable hm w'.positive C x t)).aestronglyMeasurable
  have hb (y) : ‖(oscillation C F e x t - oscillation C F f x t) y‖^2 ≤
      2*damped ((chargeLoss C F e x t + chargeLoss C F f (-x) (-t)) y) 0
        (reading C F e x t y - reading C F f x t y) := chord_le_damped (ha y)
  have hi' := hi.const_mul 2
  have hj : Integrable (fun y => ‖(oscillation C F e x t - oscillation C F f x t) y‖^2) D.ν := by
    refine hi'.mono' (hf.aemeasurable.norm.pow_const 2).aestronglyMeasurable (.of_forall fun y => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hb y
  have hL := (memLp_two_iff_integrable_sq_norm hf).mpr hj
  refine ⟨hL,?_⟩
  rw [second_norm hL]
  apply (integral_mono hj hi' hb).trans_eq
  rw [integral_const_mul,hv]
  unfold continuumCost
  ring

end Kpz.Headline.Static
