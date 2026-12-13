module

public import Kpz.Headline.TraceWindow

/-!
# A simultaneous choice of orientation

Adjoining one fair sign reverses every phase and the sign of momentum
together. The second projection has the original law, so all squared
chord integrals and their errors are unchanged.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate ENNReal Topology

namespace Kpz.Headline.Static.Reflection

open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate.Clock

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def law (μ : Measure Ω) : Measure (Bool × Ω) :=
  (2:ℝ≥0∞)⁻¹ • (μ.map (Prod.mk true) + μ.map (Prod.mk false))

instance [SFinite μ] : SFinite (law μ) := by unfold law; infer_instance

lemma project (μ : Measure Ω) : MeasurePreserving Prod.snd (law μ) μ := by
  refine ⟨measurable_snd,?_⟩
  have he (s : Bool) : (μ.map (Prod.mk s)).map Prod.snd = μ := by
    rw [Measure.map_map measurable_snd measurable_prodMk_left]
    exact Measure.map_id
  rw [law,Measure.map_smul _ measurable_snd.aemeasurable,Measure.map_add _ _ measurable_snd,he,he]
  rw [show μ+μ = (2:ℝ≥0∞) • μ by rw [← one_add_one_eq_two,add_smul,one_smul]]
  rw [smul_smul,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_smul]

def flip (z : Bool × Ω) := (!z.1,z.2)

lemma flip_preserves (μ : Measure Ω) : MeasurePreserving flip (law μ) (law μ) := by
  have hf : Measurable (flip (Ω := Ω)) :=
    ((measurable_of_countable _).comp measurable_fst).prodMk measurable_snd
  refine ⟨hf,?_⟩
  rw [law,Measure.map_smul _ hf.aemeasurable,Measure.map_add _ _ hf,
    Measure.map_map hf measurable_prodMk_left,Measure.map_map hf measurable_prodMk_left,add_comm]
  rfl

lemma integrable {g : Ω → ℝ} (hg : Integrable g μ) : Integrable (g ∘ Prod.snd) (law μ) := by
  exact (show Integrable g ((law μ).map Prod.snd) by rw [(project μ).map_eq]; exact hg).comp_measurable
    measurable_snd

lemma integral {g : Ω → ℝ} (hg : Integrable g μ) :
    (∫ y, g y.2 ∂law μ) = ∫ y, g y ∂μ := by
  have he := (project μ).map_eq
  have h₁ : Integrable g ((law μ).map Prod.snd) := by rwa [he]
  rw [← integral_map measurable_snd.aemeasurable h₁.aestronglyMeasurable,he]

lemma transfer {g : Ω → ℝ} {f : Bool × Ω → ℝ}
    (hf : ∀ y, f y = g y.2) (hg : Integrable g μ) :
    Integrable f (law μ) ∧ (∫ y, f y ∂law μ) = ∫ y, g y ∂μ := by
  rw [show f = g ∘ Prod.snd from funext hf]
  exact ⟨integrable hg,integral hg⟩

lemma pullback {P : Ω → Prop} (hp : ∀ᵐ y ∂μ, P y) : ∀ᵐ y ∂law μ, P y.2 := by
  apply ae_of_ae_map measurable_snd.aemeasurable
  rwa [(project μ).map_eq]

def orient (b : Bool) : ℂ →+* ℂ := if b then RingHom.id ℂ else conj

def signed (b : Bool) (t : ℝ) := if b then t else -t

lemma norm (b : Bool) (z : ℂ) : ‖orient b z‖ = ‖z‖ := by cases b <;> simp [orient]

lemma real (b : Bool) (z : ℂ) : (orient b z).re = z.re := by cases b <;> simp [orient]

lemma neg (b : Bool) (z : ℂ) : orient (!b) z = conj (orient b z) := by cases b <;> simp [orient]

lemma phase_signed (b : Bool) (t : ℝ) : phase (signed b t) = orient b (phase t) := by
  cases b <;> simp [signed,orient,phase,← Complex.exp_conj]

lemma mul_signed (b : Bool) (t x : ℝ) : t*signed b x = signed b (t*x) := by
  cases b <;> simp [signed]

lemma abs_signed (b : Bool) (t : ℝ) : |signed b t| = |t| := by cases b <;> simp [signed]

lemma signed_measurable {p : Ω → ℝ} (hp : Measurable p) :
    Measurable (fun y : Bool × Ω => signed y.1 (p y.2)) :=
  Measurable.ite (measurable_fst (measurableSet_singleton true))
    (hp.comp measurable_snd) (hp.comp measurable_snd).neg

lemma orient_measurable {p : Ω → ℂ} (hp : Measurable p) :
    Measurable (fun y : Bool × Ω => orient y.1 (p y.2)) := by
  have h : Measurable (fun y : Bool × Ω => if y.1 then p y.2 else conj (p y.2)) :=
    Measurable.ite (measurable_fst (measurableSet_singleton true))
      (hp.comp measurable_snd) (continuous_star.measurable.comp (hp.comp measurable_snd))
  have he (y : Bool × Ω) : orient y.1 (p y.2) = if y.1 then p y.2 else conj (p y.2) := by
    cases y with | mk b z => cases b <;> rfl
  simp_rw [he]
  exact h

def field (F : Ω → ℝ × ℝ → ℂ) (y : Bool × Ω) (z : ℝ × ℝ) := orient y.1 (F y.2 z)

def cut (D : Cut Ω) : Cut (Bool × Ω) :=
  ⟨law D.ν,fun b y => signed y.1 (D.p b y.2),fun y => signed y.1 (D.ω y.2)⟩

lemma zero {D : Cut Ω} (h : ∀ᵐ y ∂D.ν, D.p 0 y ≠ 0) :
    ∀ᵐ y ∂(cut D).ν, (cut D).p 0 y ≠ 0 := by
  filter_upwards [pullback h] with y hy
  change signed y.1 (D.p 0 y.2) ≠ 0
  simpa only [← abs_pos,abs_signed] using hy

lemma unit_cost {D : Cut Ω} (h : UnitCost D) : UnitCost (cut D) := by
  have hi : Integrable (fun y => ‖1-phase (D.p 0 y)‖^2) D.ν :=
    .of_integral_ne_zero ((show (∫ y, ‖1-phase (D.p 0 y)‖^2 ∂D.ν) = 1 from h).trans_ne one_ne_zero)
  unfold UnitCost
  refine Eq.trans ?_ h
  refine (transfer (f := fun y => ‖1-phase ((cut D).p 0 y)‖^2) ?_ hi).2
  intro y
  change ‖1-phase (signed y.1 (D.p 0 y.2))‖^2 = _
  rw [phase_signed,← map_one (orient y.1),← map_sub,norm,map_one]

end Kpz.Headline.Static.Reflection
