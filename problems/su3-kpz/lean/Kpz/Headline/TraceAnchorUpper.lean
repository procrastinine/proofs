import Kpz.Headline.TraceAnchorLimit
import Kpz.Headline.TraceAnchorMatch
import Kpz.Headline.TraceTruncate

/-!
# A uniform upper estimate for spatial comparisons

We first insert a fixed finite product in the quantum law. In contrast
with the continuously varying spatial multiplier, this enlarged finite
list has a classical limit at every separated label. Scalar convergence
of its cost and the unmatched intensity bound transfer the estimate.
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

variable {C : Cutoff} {b e N x t δ H : ℝ} {B : Board d}

/-- A fixed positive product approximates the translation at arbitrarily
large scales. The two estimates of the discrepancy may use different
measures on the same sample space. -/
def Tested (J : JointRows hS q Q κ) (B : Board d) (x δ : ℝ) : Prop :=
  ∀ R : ℝ, ∃ N : ℝ, R ≤ N ∧
    Integrable (fun y => ‖word B (modes J N) y-translation x N y.1‖^2)
      (momentumMeasure ⊗ₘ chartKernel κ N) ∧
    (∫ y, ‖word B (modes J N) y-translation x N y.1‖^2
      ∂momentumMeasure ⊗ₘ chartKernel κ N) ≤ δ^2

omit [Nonempty X] in
lemma via {a b c : X → ℂ} {μ : Measure X}
    (ha : Integrable (fun y => ‖a y-c y‖^2) μ)
    (hb : Integrable (fun y => ‖b y-c y‖^2) μ) :
    (∫ y, ‖a y-b y‖^2 ∂μ) ≤
      2*(∫ y, ‖a y-c y‖^2 ∂μ)+2*(∫ y, ‖b y-c y‖^2 ∂μ) := by
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add (ha.const_mul 2) (hb.const_mul 2)]
  refine integral_mono_of_nonneg (.of_forall fun y => sq_nonneg _)
    ((ha.const_mul 2).add (hb.const_mul 2)) (.of_forall fun y => ?_)
  have h := norm_sub_le_norm_sub_add_norm_sub (a y) (c y) (b y)
  rw [norm_sub_rev (c y)] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  nlinarith [sq_nonneg (‖a y-c y‖-‖b y-c y‖)]

set_option maxHeartbeats 1600000 in
lemma sampled (J : JointRows hS q Q κ) (w : Cell.Window C d b e N) (hn : 0 < N)
    (hv : J.VectorBound C (w.distribution Q zero_lt_one (le_refl (16*d*b)) x 0) H)
    (hf : Integrable (fun y => ‖word B (modes J N) y-translation x N y.1‖^2)
      (momentumMeasure ⊗ₘ chartKernel κ N))
    (hd : (∫ y, ‖word B (modes J N) y-translation x N y.1‖^2
      ∂momentumMeasure ⊗ₘ chartKernel κ N) ≤ δ^2) :
    let v := w.distribution Q zero_lt_one (le_refl (16*d*b)) x 0
    let h := strip (modes_measurable J N) (modes_unit J N) w x 0
    let μ := sampleLaw v.r v.ν
    ∃ E : Sample (Cell.Mark d) → ℝ, Integrable E μ ∧ (∀ᵐ s ∂μ, 0 ≤ E s) ∧
      (∫ s, E s ∂μ) ≤ 4*H+2*δ^2 ∧
      (∀ᵐ s ∂μ, s ∉ excluded v.W ∅ →
        cost (momentumMeasure ⊗ₘ chartKernel κ N) (modes J N) h B s ≤ E s) := by
  intro v h μ
  let g := fun s => cutVariance N κ (J.dynamics N x 0) (J.productDynamics v s)
  have hi : Integrable g μ := hv.sampled_integrable
  refine ⟨fun s => 2*g s+2*δ^2,(hi.const_mul 2).add (integrable_const _),?_,?_,?_⟩
  · apply Eventually.of_forall
    intro s
    have hg : 0 ≤ g s :=
      div_nonneg (integral_nonneg fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    positivity
  · rw [integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,
      integral_const,probReal_univ,one_smul]
    have hh : (∫ s, g s ∂μ) ≤ 2*H := hv.sampled
    linarith only [hh]
  filter_upwards [hv.joint.prod_right_ae] with s hs he
  obtain ⟨hi',he'⟩ := variance J w hn x s he hs
  exact (via hi' hf).trans (add_le_add (congrArg (2*·) he').le
    (mul_le_mul_of_nonneg_left hd (by norm_num)))

set_option maxHeartbeats 1600000 in
theorem Tested.bound (hp : Tested J B x δ) [SFinite D.ν]
    (hm : ∀ i, Measurable (fun z : Ω × (ℝ × ℝ) => F z.1 i z.2))
    (hu : ∀ y i z, ‖F y i z‖ = 1) (hi : Isometry D F Q)
    {K : ℝ} (w₀ : Cell.Window C d b e K)
    (hv : ∀ᶠ N : ℝ in atTop, ∃ w : Cell.Window C d b e N,
      J.VectorBound C (w.distribution Q zero_lt_one (le_refl (16*d*b)) x 0) H) :
    let u := windowLaw C d w₀.bounds.one w₀.positive x 0
    let h := strip hm hu w₀ x 0
    let μ := sampleLaw u.ρ.mass u.ρ.normalize
    Integrable (cost D.ν F h B) μ ∧
      (∫ s, cost D.ν F h B s ∂μ) ≤ 4*H+2*δ^2 := by
  intro u h μ
  let f := fun N => cost (momentumMeasure ⊗ₘ chartKernel κ N) (modes J N)
    (strip (modes_measurable J N) (modes_unit J N) w₀ x 0) B
  refine transfer_truncated (f := f) (fun N => cost_measurable (modes_measurable J N) _ _)
    (fun N s => integral_nonneg fun _ => sq_nonneg _) (cost_measurable hm _ _)
    (fun s => integral_nonneg fun _ => sq_nonneg _)
    ((quantum_limit J hm hu hi w₀ x B).mono fun _ hs => hs.2) ?_
  intro R ε he
  let K' := 16*d*b*((1+|x|+|(0:ℝ)|)/e)^6
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((eventually_ge_atTop R).and
    ((eventually_gt_atTop 0).and ((eventually_ge_atTop (K'/ε)).and hv)))
  obtain ⟨N,hn,hf,hd⟩ := hp M
  obtain ⟨hR,hN,hε,w,hw⟩ := hM N hn
  let v := w.distribution Q zero_lt_one (le_refl (16*d*b)) x 0
  have hε' : K'/N ≤ ε :=
    (div_le_iff₀ hN).mpr ((div_le_iff₀ he).mp hε |>.trans_eq (mul_comm _ _))
  obtain ⟨E,hE⟩ := sampled J w hN hw hf hd
  exact ⟨N,hR,excluded v.W ∅,E,measurable_excluded v.marks.unmatched MeasurableSet.empty,
    (exception Q w x).trans hε',hE⟩

end Anchor

end Kpz.Headline.Static
