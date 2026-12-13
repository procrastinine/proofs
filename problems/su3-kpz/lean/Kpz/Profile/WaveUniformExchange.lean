import Kpz.Profile.WaveUniformCut
import Kpz.Profile.WaveUniformTotal
import Kpz.Profile.WaveStepBlock

/-!
# From the fixed-colour exchange limits to a uniform comparison

At each finite colour number the profile and the probability law are
the ones obtained from the swap Hamiltonian. To compare them across
colours we use the cut representation of the variance, the two estimates
for the phase differences and the iterated limit.
-/

noncomputable section

open Real Set Filter MeasureTheory FourierTransform
open scoped Topology ENNReal

namespace Kpz.Profile.UniformColour

open Painleve

open Kpz.Setting Kpz.Transport
variable {g : ℝ → ℝ} {G : ℕ → ℝ → ℝ} {μ : ProbabilityMeasure ℝ}
  {P : ℕ → ProbabilityMeasure ℝ}

open Matrix

def Exchange (G : ℕ → ℝ → ℝ) (P : ℕ → ProbabilityMeasure ℝ) : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∃ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q ∧
    q ≠ 0 ∧ trace q = 0 ∧ StrongLimit q (G d) ∧ FrequencyLaw (G d) (P d)

/-- The hypothesis on the family does not require estimates uniform in
colour. For example, one can choose any valid probe in each dimension. -/
theorem exchange_family (q : ∀ d : ℕ, Matrix (Fin d) (Fin d) ℂ)
    (hq : ∀ d ≥ 2, (q d)ᴴ = q d ∧ q d ≠ 0 ∧ trace (q d) = 0) :
    ∃ (G : ℕ → ℝ → ℝ) (P : ℕ → ProbabilityMeasure ℝ), Exchange G P ∧
      ∀ (d : ℕ) [NeZero d], 2 ≤ d → StrongLimit (q d) (G d) ∧ FrequencyLaw (G d) (P d) := by
  have h : ∀ d : ℕ, ∃ (f : ℝ → ℝ) (ν : ProbabilityMeasure ℝ),
      ∀ [NeZero d], 2 ≤ d → StrongLimit (q d) f ∧ FrequencyLaw f ν := by
    intro d
    by_cases hd : 2 ≤ d
    · let : NeZero d := ⟨by omega⟩
      obtain ⟨hH,h0,ht⟩ := hq d hd
      obtain ⟨f,ν,hf,hν,_⟩ := exchange_frequency hd hH h0 ht
      exact ⟨f,ν,fun _ => ⟨hf,hν⟩⟩
    exact ⟨0,⟨Measure.dirac 0,inferInstance⟩,fun he => (hd he).elim⟩
  choose G P hp using h
  refine ⟨G,P,?_,hp⟩
  intro d _ hd
  obtain ⟨hH,h0,ht⟩ := hq d hd
  exact ⟨q d,hH,h0,ht,hp d hd⟩

theorem Exchange.quotients (h : Exchange G P) :
    ∀ᶠ d in atTop, Quotient (G d) ∧ FrequencyLaw (G d) (P d) := by
  filter_upwards [eventually_ge_atTop 2] with d hd
  let : NeZero d := ⟨by omega⟩
  obtain ⟨q,hH,h0,ht,hg,hμ⟩ := h d hd
  exact ⟨⟨hg.continuous.measurable,hg.integrable hd hH h0 ht,
    hg.even hd hH h0 ht,hg.nonneg,(Nonlinear.fraction_formula hg hd hH h0 ht hμ).1⟩,hμ⟩

variable {S : ℕ → Type*} [∀ d, MeasurableSpace (S d)] {D : ∀ d, Cut (S d)}

theorem fixed_and_joint (he : Exchange G P)
    (hg : Quotient g) (hR : Continuous (response g)) (hn : ∀ x, 0 ≤ Step.variance g x)
    (hV : ∀ᶠ d in atTop, ∀ x, (D d).limitNorm x ^ 2 = Step.variance (G d) x)
    (hf : ∀ᶠ d in atTop, (D d).Finite)
    (hi : IteratedLimit D (fun x => √(Step.variance g x)))
    (hb : BetweenEstimate D) (hd : DerivativeEstimate D) :
    (∃ μ, Converges G P g μ) ∧
    TendstoLocallyUniformly (fun d => Step.variance (G d)) (Step.variance g) atTop ∧
    ∀ (d : ℕ → ℕ) (L : ℕ → ℝ), Tendsto d atTop atTop → Tendsto L atTop atTop →
      TendstoLocallyUniformly (fun n x => (D (d n)).norm ((L n)^(-(1/3:ℝ))) x ^ 2)
        (Step.variance g) atTop := by
  have hw := widths_of_cuts hf hi hb hd
  have hc : Continuous (fun x => √(Step.variance g x)) :=
    (continuous_abs.add (gamma_continuous hg.integrable hg.even)).sqrt
  have hz : (fun x => √(Step.variance g x) ^ 2) = Step.variance g :=
    funext fun x => Real.sq_sqrt (hn x)
  have hh := hw.fixed_square hc
  rw [hz] at hh
  have hv : TendstoLocallyUniformly (fun d => Step.variance (G d)) (Step.variance g) atTop := by
    rw [Metric.tendstoLocallyUniformly_iff] at hh ⊢
    intro ε hε x
    obtain ⟨U,hU,h⟩ := hh ε hε x
    refine ⟨U,hU,?_⟩
    filter_upwards [h,hV] with d h' hd'
    intro y hy
    rw [← hd' y]
    exact h' y hy
  refine ⟨converges_of_covariance he.quotients ?_ hg hR,hv,fun d L hud huL => ?_⟩
  · intro x
    have h := tendstoLocallyUniformly_iff_forall_isCompact.mp hv {x} isCompact_singleton
    have hu := (h.tendsto_at (mem_singleton x)).sub_const |x|
    simpa only [Step.variance,add_sub_cancel_left] using hu
  have hj := hw.joint_square hc hud huL
  rwa [hz] at hj

/-- The original uniform separation, strengthened to a finite set of
positive rational probes. -/
theorem Converges.separation {F W A B : ℝ → ℝ} (h : Converges G P g μ)
    (ha : Airy.Asymptotics A B) (hc : Airy.SmallError F (Airy.colourIntegral A B))
    (hs : Airy.SmallError W (Airy.stationaryIntegral A B))
    (hF : Shape (density F 2)) (hW : Shape (density W 1)) (he : response g = cosine (density F 2)) :
    EventualGap (fun d => response (G d)) (cosine (density W 1)) ∧
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀,
      δ ≤ ⨅ a : Ioi (0:ℝ), ⨆ k : Icc (0:ℝ) K, |response (G d) k.val - cosine (density W 1) (a.val*k.val)| := by
  have hg := h.finite_test (ha.tails_of_reduction hc hs) hF hW he
  exact ⟨hg,hg.inf_sup (h.sequence.mono fun _ hd => continuous_response hd.1.even hd.2)
    (cosine_continuous hW.integrable hW.even)⟩

end Kpz.Profile.UniformColour
