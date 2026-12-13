import Kpz.Headline.TraceAnchorTail
import Kpz.Profile.WaveUniformDeparture

/-!
# The same spatial probe in the cut and at finite lattice spacing

For each spatial displacement we choose one deterministic list on the
limiting cut. Its comparison with the translation converges on compact
momentum shells by weak convergence. A uniform bound outside the shells
then supplies the same comparison on arbitrarily large lattices.
-/

noncomputable section

open Real Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ComplexConjugate NNReal ProbabilityTheory

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock Kpz.Profile.UniformColour.Certificate.Clock.Data
open Kpz.Profile.Gauge Kpz.LaxFamily Angular.RankOne

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [Nonempty X] {D : Cut Ω} {d : ℕ} [NeZero d] [NeZero (d-1)]
  {Q q : Matrix (Fin d) (Fin d) ℂ}
  {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {u : SignedLaw X}
  {A P T : Ω → ℝ} {κ : Kernel ℝ Y} [IsMarkovKernel κ]
  {n : ℕ} {S : Setting n d} {hS : IsDefiningSU S}
  {J : JointRows hS q Q κ}


namespace Anchor

open Kpz.Profile.Cut.JointRows

open Kpz.Transport Kpz.Rows.Gate
variable {B : Board d} {δ x : ℝ}

omit [NeZero d] [NeZero (d-1)] in
private lemma continuous_word {k : ℕ} (L : List (Fin k)) :
    Continuous (fun z : Fin k → ℂ => (L.map z).prod) := by
  induction L with
  | nil => exact continuous_const
  | cons i L ih =>
    simp only [List.map_cons,List.prod_cons]
    exact (continuous_apply i).mul ih

lemma shells (C : State J) (B : Board d) (x : ℝ) {l : ℝ} (hl : 0 < l) (H : ℝ) :
    Tendsto (fun N => ∫ y in shell Prod.fst l H, waveGap J B x N y
      ∂momentumMeasure ⊗ₘ chartKernel κ N) C.W
      (𝓝 (∫ y in shell Views.momentum l H,
        ‖word B field y-UniformColour.phase (x*(-Views.momentum y))‖^2 ∂C.ν)) := by
  have hm (N : ℝ) : Measurable (word B (modes J N)) :=
    word_measurable (modes_measurable J N) B
  have hm' : Measurable (word B field) :=
    signal_measurable (fun z => field_measurable (0 : Fin (d-1)) z) _ _
  refine Chord.shell_limit C.large measurable_fst
    (ν := fun N => momentumMeasure ⊗ₘ chartKernel κ N)
    (fun N => Measure.fst_compProd _ _) Views.momentum_measurable C.distribution
    hm (fun N => word_unit (modes_unit J N) B) hm' (word_unit field_unit B)
    (G := fun p => UniformColour.phase (x*(-p))) (by unfold UniformColour.phase; fun_prop)
    (fun _ => Complex.norm_exp_I_mul_ofReal _) (translation_measurable x)
    (fun _ _ => Complex.norm_exp_I_mul_ofReal _) (translation_limit x) ?_ hl H
  intro f g hf hg
  exact C.cylinder (fun i => (0,(B.s i).r,(B.s i).v)) (hf.comp (continuous_word B.L)) hg

private lemma scales {A ε : ℝ} (ha : 0 ≤ A) (he : 0 < ε) :
    ∃ l H : ℝ, 0 < l ∧ 0 < H ∧ A*l+4/H < ε := by
  refine ⟨ε/2/(A+1),16/ε,by positivity,by positivity,?_⟩
  have h : A*(ε/2/(A+1)) < ε/2 := by
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith
  rw [div_div_eq_mul_div]
  linarith

lemma tested (C : State J) (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0)
    (hd : 0 < δ) (hf : Integrable (fun y => ‖word B field y-C.initial.space x y‖^2) C.ν)
    (hb : (∫ y, ‖word B field y-C.initial.space x y‖^2 ∂C.ν) ≤ (δ/2)^2) :
    Tested J B x δ := by
  let := C.proper
  intro R
  let A := 2*listSize d B.s+2*x^2
  have ha : 0 ≤ A := by unfold A listSize rowSize; positivity
  obtain ⟨l,H,hl,hH,he⟩ := scales ha (show 0 < δ^2/2 by positivity)
  have hs : (∫ y in shell Views.momentum l H,
      ‖word B field y-UniformColour.phase (x*(-Views.momentum y))‖^2 ∂C.ν) < δ^2/2 :=
    (setIntegral_le_integral hf (.of_forall fun _ => sq_nonneg _)).trans_lt
      (hb.trans_lt (by nlinarith [sq_pos_of_pos hd]))
  have h₁ := ((eventually_ge_atTop R).and (tight J B x hh ht hq hl hH)).filter_mono C.large
  obtain ⟨N,⟨hN,hi,hb⟩,hs⟩ := (h₁.and ((shells C B x hl H).eventually (gt_mem_nhds hs))).exists
  exact ⟨N,hN,hi,hb.trans ((add_lt_add hs he).le.trans_eq (by ring))⟩

private lemma pull {μ : Measure Ω} {g : Ω → ℝ} {f : Bool × Ω → ℝ}
    (he : ∀ y, f y = g y.2) (hm : Measurable g) (hi : Integrable f (Reflection.law μ)) :
    Integrable g μ ∧ (∫ y, f y ∂Reflection.law μ) = ∫ y, g y ∂μ := by
  rw [show f = g ∘ Prod.snd from funext he] at hi ⊢
  have hg := ((Reflection.project μ).integrable_comp hm.aestronglyMeasurable).mp hi
  exact ⟨hg,Reflection.integral hg⟩

omit [IsMarkovKernel κ] in
private lemma reflected (C : State J)
    (h : Close (Reflection.cut C.initial).ν (word B (Reflection.stack field))
      ((Reflection.cut C.initial).space x) (δ/2)) :
    Integrable (fun y => ‖word B field y-C.initial.space x y‖^2) C.ν ∧
    (∫ y, ‖word B field y-C.initial.space x y‖^2 ∂C.ν) ≤ (δ/2)^2 := by
  have hm : Measurable (word B field) :=
    signal_measurable (fun z => field_measurable (0 : Fin (d-1)) z) _ _
  have hp : Measurable (C.initial.space x) := by
    have hs : Continuous UniformColour.phase := by unfold UniformColour.phase; fun_prop
    exact hs.measurable.comp (measurable_const.mul Views.momentum_measurable.neg)
  have hi := (memLp_two_iff_integrable_sq_norm h.finite.aestronglyMeasurable).mp h.finite
  have hh := pow_le_pow_left₀ lpNorm_nonneg h.bound 2
  rw [second_norm h.finite] at hh
  have he (y : PhysicalSpace d) :
      ‖(word B (Reflection.stack field)-(Reflection.cut C.initial).space x) y‖^2 =
        ‖word B field y.2-C.initial.space x y.2‖^2 := by
    simp only [Pi.sub_apply,word,signal,Reflection.stack,Reflection.cut,Cut.space,
      Reflection.mul_signed,Reflection.phase_signed]
    conv_rhs => rw [← Reflection.norm y.1, map_sub, map_list_prod, List.map_map]
    rfl
  obtain ⟨hg,hg'⟩ := pull (μ := C.ν) he ((hm.sub hp).norm.pow_const _) hi
  exact ⟨hg,hg'.symm.trans_le hh⟩

/-- Every nonnegative displacement can be tested by a single list of distinct
rapidities, with an arbitrarily small error in both spectral models. -/
def Access (D : Cut Ω) (F : Ω → Fin (d-1) → ℝ × ℝ → ℂ) (J : JointRows hS q Q κ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → ∀ δ : ℝ, 0 < δ → ∃ B : Board d,
    Close D.ν (word B F) (D.space x) (δ/2) ∧ Tested J B x δ

theorem access {J : JointRows hS q (normalizedProbe q) κ}
    (C : State J) {E : Cut (PhysicalSpace d)}
    (he : Model E (Reflection.stack field) q) (hν : E.ν = (Reflection.cut C.initial).ν)
    (hp : E.p 0 = (Reflection.cut C.initial).p 0) :
    Access E (Reflection.stack field) J := by
  intro x hx δ hd
  obtain ⟨B,_,hB,_⟩ := he.source.origin.rectangle he.stationary he.measurable
    he.source.regular 0 0 hx (le_refl 0) (half_pos hd)
  refine ⟨B,hB,?_⟩
  have hv : E.space x = (Reflection.cut C.initial).space x := by unfold Cut.space; rw [hp]
  have hb : Close E.ν (word B (Reflection.stack field)) (E.space x) (δ/2) := hB
  rw [hν,hv] at hb
  obtain ⟨hi,hh⟩ := reflected C hb
  exact tested C he.hermitian he.traceless he.nonzero hd hi hh

end Anchor

end Kpz.Headline.Static
