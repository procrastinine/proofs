import Kpz.ModeExclusion.Parabola
import Kpz.ModeExclusion.Gaussian

/-!
# Brownian and stationary unit-interval estimates

On a centered unit interval the random supremum of a Brownian
increment has a position-independent tenth moment. The growth with
the position of the interval therefore comes only from its Gaussian
value at a single endpoint. A stationary section needs no such factor.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion

open scoped ENNReal NNReal RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ}
variable {r : ℝ≥0}

variable {F G : Ω → ℝ → ℝ} {C D : ℝ}


/-- A uniform moment bound on both unit intervals at distance j
from zero. For Airy sections we use this for the process itself. -/
def UnitControl (μ : Measure Ω) (F : Ω → ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ (j : ℕ) (a : ℝ), |a| = 1 →
    ∃ M : Ω → ℝ, Measurable M ∧ Integrable M μ ∧ (∫ ω, M ω ∂μ) ≤ C ∧
      ∀ᵐ ω ∂μ, ∀ s : ℝ, j ≤ s → s ≤ j+1 → (F ω (a*s))^10 ≤ M ω

/-- For a Brownian section use the marginal variance and the same
unit-interval bound on increments from the nearer endpoint. -/
structure BrownianControl (μ : Measure Ω) (F : Ω → ℝ → ℝ) (v : ℝ≥0) (C : ℝ) : Prop where
  zero : ∀ᵐ ω ∂μ, F ω 0 = 0
  values : ∀ (j : ℕ) (a : ℝ), |a| = 1 →
    HasLaw (fun ω => F ω (a*j)) (gaussianReal 0 (v*j)) μ
  increments : ∀ (j : ℕ) (a : ℝ), |a| = 1 →
    ∃ M : Ω → ℝ, Measurable M ∧ Integrable M μ ∧ (∫ ω, M ω ∂μ) ≤ C ∧
      ∀ᵐ ω ∂μ, ∀ s : ℝ, j ≤ s → s ≤ j+1 → (F ω (a*s) - F ω (a*j))^10 ≤ M ω

def splitCost (v C : ℝ) : ℝ := 2^9 * (C + 945*v^5)

private def Half (μ : Measure Ω) (F : Ω → ℝ → ℝ) (a C : ℝ) : Prop :=
  ∀ j : ℕ, ∃ M : Ω → ℝ, Measurable M ∧ Integrable M μ ∧
    (∫ ω, M ω ∂μ) ≤ C*((j:ℝ)+1)^5 ∧
    ∀ᵐ ω ∂μ, ∀ s : ℝ, j ≤ s → s ≤ j+1 → (F ω (a*s))^10 ≤ M ω

omit [IsProbabilityMeasure μ] in
private lemma halves (hu : ∀ a, |a| = (1:ℝ) → Half μ F a C) : Envelope μ F (2*C) := by
  intro j
  obtain ⟨A,hA,ai,ha,ha'⟩ := hu 1 (by simp) j
  obtain ⟨B,hB,bi,hb,hb'⟩ := hu (-1) (by simp) j
  refine ⟨fun ω => A ω+B ω,hA.add hB,ai.fun_add bi,?_,?_⟩
  · rw [integral_add ai bi]
    linarith
  · filter_upwards [ha',hb'] with ω a b s h₀ h₁
    have ha := a |s| h₀ h₁
    have hb := b |s| h₀ h₁
    rw [one_mul] at ha
    rw [neg_one_mul] at hb
    have hu : 0 ≤ A ω := le_trans (by positivity) ha
    have hv : 0 ≤ B ω := le_trans (by positivity) hb
    rcases le_total 0 s with h | h
    · rw [abs_of_nonneg h] at ha
      exact ha.trans (le_add_of_nonneg_right hv)
    · rw [abs_of_nonpos h,neg_neg] at hb
      exact hb.trans (le_add_of_nonneg_left hu)

omit [IsProbabilityMeasure μ] in
lemma UnitControl.envelope (hu : UnitControl μ F C) (hc : 0 ≤ C) :
    Envelope μ F (2*C) := by
  refine halves fun a ha j => ?_
  obtain ⟨M,hm,hi,hv,hp⟩ := hu j a ha
  exact ⟨M,hm,hi,hv.trans (le_mul_of_one_le_right hc
    (one_le_pow₀ (by simp))),hp⟩

omit [IsProbabilityMeasure μ] in
lemma UnitControl.centered (hu : UnitControl μ F C) (hc : 0 ≤ C) :
    Envelope μ (fun ω s => F ω s - F ω 0) (2^9*(2*C+C)) := by
  have he := hu.envelope hc

  have h0 : Envelope μ (fun ω _ => F ω 0) C := by
    intro j
    obtain ⟨M,hm,hi,hv,hp⟩ := hu 0 1 (by simp)
    refine ⟨M,hm,hi,hv.trans (le_mul_of_one_le_right hc
      (one_le_pow₀ (by simp))),?_⟩
    filter_upwards [hp] with ω hω s _ _
    simpa using hω 0 (by simp) (by simp)
  exact he.add h0.neg

theorem BrownianControl.envelope {v : ℝ≥0} (h : BrownianControl μ F v C) (hc : 0 ≤ C) :
    Envelope μ F (2*splitCost v C) := by
  refine halves fun a ha j => ?_
  obtain ⟨M,hm,hi,hv,hp⟩ := h.increments j a ha
  let Y := fun ω => F ω (a*j)
  have hy : HasLaw Y (gaussianReal 0 (v*j)) μ := h.values j a ha
  have hy' := pow_integrable (n:=10) (Normal.finite hy (by simp)) (by decide)
  let N := fun ω => 2^9 * (M ω + Y ω^10)
  have hN : Integrable N μ := (hi.fun_add hy').const_mul _
  let e := hN.aemeasurable
  refine ⟨e.mk N,e.measurable_mk,hN.congr e.ae_eq_mk,?_,?_⟩
  · rw [← integral_congr_ae e.ae_eq_mk]
    unfold N
    rw [integral_const_mul,integral_add hi hy']
    change 2^9 * ((∫ ω, M ω ∂μ) + raw μ Y 10) ≤ _
    rw [Normal.raw_succ hy 8,Normal.eighth hy,splitCost]
    push_cast
    have e : (j:ℝ)^5 ≤ ((j:ℝ)+1)^5 := by gcongr; linarith
    have e' : 1 ≤ ((j:ℝ)+1)^5 := one_le_pow₀ (by simp)
    linarith [mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (v:ℝ)^5),
      mul_le_mul_of_nonneg_left e' hc]
  · filter_upwards [hp,e.ae_eq_mk] with ω hω he s hs hs'
    rw [← he]
    have hmul := Even.add_pow_le (a:=F ω (a*s) - F ω (a*j))
      (b:=F ω (a*j)) (by decide : Even 10)
    rw [sub_add_cancel] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_left (add_le_add (hω s hs hs') le_rfl)
      (by positivity))

end Kpz.ModeExclusion
