import Kpz.Headline.TraceCorrelation
import Kpz.Headline.TraceAnchorMean

/-!
# Testing a law on the lattice and in the classical chart

The same signed list has two realizations, with rounded and continuous
widths. The list estimate applies to its mean and to the product of any
two independently realized means.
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


namespace Correlation

open Kpz.Profile.Cut.JointRows

open Kpz.Transport

structure Match (μ : Measure Ω) (ν : Measure Y) (f : Ω → ℂ) (g : Y → ℂ)
    (ε : ℝ) : Prop where
  left : Integrable (loss f) μ
  right : Integrable (loss g) ν
  error : |total μ f-total ν g| ≤ ε

variable {μ : Measure Ω} {ν : Measure Y} {f a w : Ω → ℂ} {g b z : Y → ℂ}
  {ε H R N δ K L : ℝ}

lemma Match.mono (h : Match μ ν f g ε) (he : ε ≤ H) : Match μ ν f g H :=
  ⟨h.left,h.right,h.error.trans he⟩

lemma Match.transfer (hf : Probe μ f H) (hg : Probe ν g H) (ha : Match μ ν a b ε)
    (hs : Match μ ν (a*f) (b*g) ε) (hw : Close μ a w K) (hz : Close ν b z K) :
    Integrable (value f w) μ ∧ Integrable (value g z) ν ∧
    |(∫ y, value f w y ∂μ)-(∫ y, value g z y ∂ν)| ≤ 2*(ε+K*√(2*H)) := by
  obtain ⟨hi,h₁⟩ := hf.project hw ha.left hs.left
  obtain ⟨hj,h₂⟩ := hg.project hz ha.right hs.right
  refine ⟨hi,hj,?_⟩
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂,abs_le.mp ha.error,abs_le.mp hs.error]

abbrev lattice (κ : Kernel ℝ Y) (N : ℝ) := momentumMeasure ⊗ₘ chartKernel κ N

def pull (N : ℝ) (W : ℝ × Y → ℂ) := W ∘ liftChart N

variable {W : ℝ × Y → ℂ}

omit [IsMarkovKernel κ] in
lemma pull_measurable (hW : Measurable W) (N : ℝ) : Measurable (pull N W) :=
  hW.comp (liftChart_measurable N)

lemma pull_cost (hn : 0 < N) (hW : Measurable W)
    (hi : Integrable (deviation W) (brillouin ⊗ₘ κ)) :
    Integrable (loss (pull N W)) (lattice κ N) ∧
      total (lattice κ N) (pull N W) = expense κ N W := by
  have hm : Measurable (loss W) := measurable_const.sub (Complex.continuous_re.measurable.comp hW)
  refine ⟨(chart_integrable κ hn hm).mpr (hi.div_const _),?_⟩
  exact (chart_integral κ hn hm).trans (integral_div _ _)

omit [NeZero d] [NeZero (d-1)] in
lemma mean_loss (h : Measurement u F A P T) (y : Ω) :
    loss h.mean y = damped (A y) (P y) (T y)/2 := by
  rw [loss,Measurement.mean,h.exponent,Complex.exp_re,damped]
  simp
  rw [←Real.cos_neg (T y-P y),neg_sub]

variable {V : ℝ × Y → X → ℂ}

omit [NeZero (d-1)] in
lemma classical [SFinite D.ν] (hi : Isometry D F Q) (h : Measurement u F A P T) :
    Integrable (loss h.mean) D.ν ∧ total D.ν h.mean = u.cost Q := by
  obtain ⟨L⟩ := h.lists hi
  obtain ⟨_,ht,he⟩ := L.average
  have hw := funext (mean_loss h)
  unfold total
  rw [hw,integral_div,he]
  exact ⟨ht.div_const _,by ring⟩

omit [NeZero (d-1)] [IsMarkovKernel κ] in
lemma quantum_measurable (hm : Measurable (Function.uncurry V)) : Measurable (u.mean V) :=
  (joint_sampleProduct hm).stronglyMeasurable.integral_prod_left'.measurable

omit [NeZero (d-1)] in
lemma matched [SFinite D.ν] (hi : Isometry D F Q) (h : Measurement u F A P T)
    (hv : u.Realization J V N (N^δ) R) (hr : 1 ≤ R)
    (ht : TestScale N δ) (hb : LawBudget Q H) :
    Match D.ν (lattice κ N) h.mean (pull N (u.mean V)) (listBudget R H N δ) := by
  obtain ⟨ha,he⟩ := classical hi h
  obtain ⟨hc,hf⟩ := hv.estimate hr ht hb
  obtain ⟨hg,hh⟩ := pull_cost (zero_lt_one.trans_le ht.scale)
    (quantum_measurable hv.measurable) hc
  exact ⟨ha,hg,by rw [he,hh,abs_sub_comm]; exact hf⟩

end Correlation
end Kpz.Headline.Static
