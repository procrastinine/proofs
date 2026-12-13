import Kpz.Profile.WaveSamples
import Kpz.Profile.WaveRectangleRows
import Kpz.Profile.WaveCutoff

/-!
# A global spectral model for the local approximation

Each marked row is a rectangular transfer operator, possibly in reverse
orientation. Its action on the charge space is represented by a multiplier.
The same model gives all sampled fibre products near zero momentum. Away
from that interval, norm contraction alone bounds the approximants.
-/
noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily
open scoped NNReal

variable {X : Type*} [MeasurableSpace X] {n : ℕ}
  {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ} {α A N : ℝ}

lemma low_momentum {P : ℝ → Prop} (hn : 1 ≤ N)
    (h : ∀ᵐ k ∂brillouin, |k| ≤ N^(-2+1/10:ℝ) → P k) :
    ∀ᵐ k : ℝ, |k| ≤ N^(-2+1/10:ℝ) → P k := by
  rw [brillouin,Measure.ae_ennreal_smul_measure_iff
    (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)),ae_restrict_iff' measurableSet_Ioc] at h
  filter_upwards [h] with k hk hu
  have hh : N^(-2+1/10:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
  have hb := abs_le.mp (hu.trans hh)
  exact hk ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩ hu

structure GlobalSample (X Ω : Type*) [MeasurableSpace X] [MeasurableSpace Ω]
    {d n : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
    (q Q : Matrix (Fin d) (Fin d) ℂ) (α A N : ℝ) extends SignedDistribution X d α A N where
  κ : Kernel ℝ Ω
  markov : IsMarkovKernel κ
  spectrum : ChargeSpectrum Q κ
  F : ℝ × Ω → X → ℂ
  measurable : Measurable (Function.uncurry F)
  unit : ∀ p x, ‖F p x‖ = 1
  diagonal : ∀ x, Diagonal spectrum (orientedRow (rectangularRows S hS) (i x) (v x))
    (fun p => F p x)
  moments : ∀ᵐ k ∂brillouin, |k| ≤ N^(-2+1/10:ℝ) →
    ∃ w a u : Ω → ℝ, TruncationBounds q α A N k (κ k) w a u
      (fun z => poissonPhase r ν (F (k,z))) (fun z => poissonLoss r ν (F (k,z)))

lemma local_spectrum_of_diagonal [IsMarkovKernel κ] {D : ChargeSpectrum Q κ}
    {F : ℝ × Ω → X → ℂ} {T : X → Hs d →L[ℂ] Hs d}
    {r : ℝ≥0} {ν : Measure X} [IsProbabilityMeasure ν]
    (htr : trace q = 0) (hq : ev q = qv Q 0) (hn : 1 ≤ N)
    (hd : ∀ x, Diagonal D (T x) (fun p => F p x))
    (hm : Measurable (Function.uncurry F)) (hu : ∀ p x, ‖F p x‖ = 1)
    (hT : ∀ Y : Hs d, StronglyMeasurable fun x => T x Y)
    (hf : ∀ x k, Fibred k (T x))
    (hb : ∀ᵐ k ∂brillouin, |k| ≤ N^(-2+1/10:ℝ) →
      ∃ w a u : Ω → ℝ, TruncationBounds q α A N k (κ k) w a u
        (fun z => poissonPhase r ν (F (k,z))) (fun z => poissonLoss r ν (F (k,z)))) :
    ∀ᵐ k : ℝ, |k| ≤ N^(-2+1/10:ℝ) → ∃ (μ : ProbabilityMeasure Ω) (f : Ω → X → ℂ),
      LocalSpectrum q T r ν α A N k μ f := by
  have he := Diagonal.sample_conditional hd htr hq hm hu hT hf (sampleLaw r ν)
  apply low_momentum hn
  filter_upwards [he,hb] with k hk hb' hc
  refine ⟨⟨κ k,inferInstance⟩,fun z => F (k,z),?_,fun z => hu (k,z),hk,hb' hc⟩
  exact hm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

private lemma pair_strong {Y Z E : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    [TopologicalSpace E] {f : Y → Z → E} {i : X → Y} {v : X → Z}
    (hf : StronglyMeasurable (fun p : Y × Z => f p.1 p.2))
    (hi : Measurable i) (hv : Measurable v) :
    StronglyMeasurable (fun x => f (i x) (v x)) :=
  hf.comp_measurable (hi.prodMk hv)

private lemma signed_measurable {R : RowOperators d} {C : ℝ}
    (h : RealRows R C) (w : SignedDistribution X d α A N) (Y : Hs d) :
    StronglyMeasurable fun x => orientedRow R (w.i x) (w.v x) Y :=
  pair_strong (f := fun i u => orientedRow R i u Y) (h.measurable Y) w.index w.rapidity

private lemma signed_fibred {R : RowOperators d} {C : ℝ}
    (h : RealRows R C) (hc : 0 < C) (w : SignedDistribution X d α A N)
    (x : X) (k : ℝ) : Fibred k (orientedRow R (w.i x) (w.v x)) :=
  (h.decay (w.i x) (w.v x)).fibred (by positivity)
    (mul_pos hc (rowSpan_pos _ _)) k

theorem GlobalSample.local_spectrum (w : GlobalSample X Ω hS q Q α A N)
    (htr : trace q = 0) (hq : ev q = qv Q 0) (hn : 1 ≤ N) :
    ∀ᵐ k : ℝ, |k| ≤ N^(-2+1/10:ℝ) → ∃ (μ : ProbabilityMeasure Ω) (F : Ω → X → ℂ),
      LocalSpectrum q (fun x => orientedRow (rectangularRows S hS) (w.i x) (w.v x))
        w.r w.ν α A N k μ F := by
  let _ := w.markov
  have hr := rectangularRows_real S hS
  exact local_spectrum_of_diagonal
    (T := fun x => orientedRow (rectangularRows S hS) (w.i x) (w.v x))
    (F := w.F) (D := w.spectrum) (r := w.r) (ν := w.ν)
    htr hq hn w.diagonal w.measurable w.unit
    (signed_measurable hr w.toSignedDistribution)
    (signed_fibred hr (zero_lt_one.trans_le (Casimir.lengthConstant_one _)) w.toSignedDistribution)
    w.moments

def GlobalProducts (X Ω : Type*) [MeasurableSpace X] [MeasurableSpace Ω]
    {d n : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
    (q : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ Q : Matrix (Fin d) (Fin d) ℂ, ev q = qv Q 0 ∧
    ∀ α : ℝ, 0 < α → α < 1/100 → ∃ A : ℝ, Casimir.lengthConstant d ≤ A ∧
      ∀ᶠ N : ℝ in atTop, Nonempty (GlobalSample X Ω hS q Q α A N)

theorem GlobalProducts.realProducts (h : GlobalProducts X Ω hS q) (htr : trace q = 0) :
    RealProducts X Ω q (rectangularRows S hS) := by
  obtain ⟨Q,hq,h⟩ := h
  intro α ha ha'
  obtain ⟨A,hA,h⟩ := h α ha ha'
  refine ⟨A,(Casimir.lengthConstant_one d).trans hA,(rectangularRows_real S hS).increase hA,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with N hN hn
  obtain ⟨w⟩ := hN
  exact ⟨⟨w.toSignedDistribution,w.local_spectrum htr hq hn⟩⟩

end Kpz.Profile.Cut
