module

public import Kpz.Profile.WaveMomentumWindow
public import Kpz.Profile.WaveAngleLift
public import Kpz.Profile.WaveMomentumField
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Removing the momentum windows

The squared chord of a unitary has a universal upper bound. A
quadratic bound on its conditional expectation gives control at the
other endpoint, where the momentum measure is infinite. Consequently
convergence on bounded annuli determines the entire cost.
-/

@[expose] public section
noncomputable section

open Real Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory

namespace Kpz.Headline.Static

open Kpz.Profile.UniformColour.Certificate.Clock

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
  {A l H : ℝ}

def shell (p : Ω → ℝ) (l H : ℝ) := {y | |p y| ∈ Ioc l H}

lemma shell_measurable {p : Ω → ℝ} (hp : Measurable p) (l H : ℝ) :
    MeasurableSet (shell p l H) := (continuous_abs.measurable.comp hp) measurableSet_Ioc

lemma trim {f : ℝ × Ω → ℝ} (hA : 0 ≤ A)
    (hf : Integrable f (momentumMeasure ⊗ₘ κ)) (hb : ∀ y, f y ∈ Icc (0:ℝ) 4)
    (hc : ∀ᵐ p ∂momentumMeasure, (∫ y, f (p,y) ∂κ p) ≤ A*p^2)
    (hl : 0 < l) (hH : 0 < H) :
    let u := ∫ y in shell Prod.fst l H, f y ∂momentumMeasure ⊗ₘ κ
    let v := ∫ y, f y ∂momentumMeasure ⊗ₘ κ
    u ≤ A*H ∧ u ≤ v ∧ v ≤ u + (A*l + 4/H) := by
  let g (p : ℝ) := ∫ y, f (p,y) ∂κ p
  have hg : Integrable g momentumMeasure := by
    have h := ((Measure.integrable_compProd_iff hf.aestronglyMeasurable).mp hf).2
    simpa only [fun y => Real.norm_of_nonneg (hb y).1] using h
  have hg₀ (p : ℝ) : 0 ≤ g p := integral_nonneg (fun y => (hb _).1)
  have hg₁ : ∀ᵐ p ∂momentumMeasure, g p ≤ 4 := by
    filter_upwards [((Measure.integrable_compProd_iff hf.aestronglyMeasurable).mp hf).1] with p hp
    simpa using integral_mono hp (integrable_const (4:ℝ)) (fun y => (hb (p,y)).2)
  let E := shell id l H
  have hE : MeasurableSet E := shell_measurable measurable_id _ _
  have he : (∫ y in shell Prod.fst l H, f y ∂momentumMeasure ⊗ₘ κ) =
      ∫ p in E, g p ∂momentumMeasure := by
    rw [show shell (Prod.fst : ℝ × Ω → ℝ) l H = E ×ˢ univ by ext; simp [shell,E],
      Measure.setIntegral_compProd hE MeasurableSet.univ hf.integrableOn]
    simp only [Measure.restrict_univ,g]
  dsimp only
  rw [he,Measure.integral_compProd hf,← integral_indicator hE]
  have hi := hg.indicator hE
  have hn : 0 ≤ A/2 := by positivity
  obtain ⟨hu,hu'⟩ := Window.low_cost (show 0 < 2*H by positivity) 1
  obtain ⟨hv,hv'⟩ := Window.low_cost (show 0 < 2*l by positivity) 1
  obtain ⟨hw,hw'⟩ := Window.high_cost hH
  have hh := hv.const_mul (A/2)
  refine ⟨(integral_mono_ae hi (hu.const_mul (A/2)) ?_).trans ?_,
    integral_mono hi hg (indicator_le_self' (fun p _ => hg₀ p)),
    (integral_mono_ae hg (hi.add (hh.add hw)) ?_).trans ?_⟩
  · filter_upwards [hc] with p hp
    by_cases h : p ∈ E
    · have hz : |p| < 2*H := by linarith only [show |p| ≤ H from h.2,hH]
      rw [indicator_of_mem h,Window.low,ite_eq_left hz]
      unfold g
      exact hp.trans_eq (by ring)
    rw [indicator_of_notMem h]
    unfold Window.low
    split <;> positivity
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hu' hn).trans_eq (by ring)
  · filter_upwards [hc,hg₁] with p hp hq
    simp only [Pi.add_apply]
    by_cases h : p ∈ E
    · rw [indicator_of_mem h]
      apply le_add_of_nonneg_right
      unfold Window.low Window.high
      split_ifs <;> positivity
    rw [indicator_of_notMem h,zero_add]
    by_cases h' : H < |p|
    · rw [Window.high,ite_eq_left h']
      refine hq.trans ?_
      have ht : 0 ≤ A/2 * Window.low (2*l) 1 p := by unfold Window.low; split <;> positivity
      linarith only [ht]
    have hz : |p| < 2*l := by
      have hy : |p| ≤ l := le_of_not_gt fun hy => h ⟨hy,le_of_not_gt h'⟩
      linarith
    rw [Window.low,ite_eq_left hz,Window.high,ite_eq_right h',add_zero]
    exact hp.trans_eq (by ring)
  rw [integral_add' hi (hh.add hw),integral_add' hh hw,integral_const_mul]
  exact add_le_add le_rfl (add_le_add ((mul_le_mul_of_nonneg_left hv' hn).trans_eq (by ring)) hw')

open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock.Data

lemma shell_finite {D : Cut Ω} (hp : ∀ t, Measurable (D.p t)) (hs : ScaleLaw D)
    (hu : UnitCost D) (hl : 0 < l) (hH : 0 < H) :
    IntegrableOn (fun _ => (1:ℝ)) (shell (D.p 0) l H) D.ν := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (H/l) (by norm_num : (1:ℝ) < 2)
  suffices ∀ j : ℕ, ∀ R : ℝ, 0 < R → R ≤ 2^j*l →
      IntegrableOn (fun _ => (1:ℝ)) (shell (D.p 0) l R) D.ν from
    this n H hH ((div_lt_iff₀ hl).mp hn).le
  intro j
  induction j with
  | zero =>
    intro R _ hR
    rw [pow_zero,one_mul] at hR
    rw [show shell (D.p 0) l R = ∅ by
      ext y
      simp only [shell,mem_ofPred_eq,mem_Ioc,notMem_empty,iff_false]
      exact fun h => (not_lt_of_ge (h.2.trans hR)) h.1]
    exact integrableOn_empty
  | succ j ih =>
    intro R hr hR
    have h₁ := ih (R/2) (by positivity) (by rw [pow_succ] at hR; linarith)
    have h₂ := (annulus_mass hp hs hu hr).1
    refine (h₁.union h₂).mono_set fun y hy => ?_
    rcases le_or_gt |D.p 0 y| (R/2) with h|h
    · exact Or.inl ⟨hy.1,h⟩
    exact Or.inr ⟨h,hy.2⟩

theorem recover_le {μ : Measure Ω} {p f : Ω → ℝ} {z : ℝ}
    (hp : Measurable p) (hz : ∀ᵐ y ∂μ, p y ≠ 0) (hm : Measurable f)
    (hf : ∀ y, 0 ≤ f y)
    (hb : ∀ l H : ℝ, 0 < l → 0 < H →
      IntegrableOn f (shell p l H) μ ∧
      (∫ y in shell p l H, f y ∂μ) ≤ z) :
    Integrable f μ ∧ (∫ y, f y ∂μ) ≤ z := by
  let R (n : ℕ) := (n:ℝ)+1
  have hr (n : ℕ) : 0 < R n := by unfold R; positivity
  have hR : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  let E (n : ℕ) := shell p (1/R n) (R n)
  have he (n : ℕ) := hb (1/R n) (R n) (by have := hr n; positivity) (hr n)
  have hE (n : ℕ) : MeasurableSet (E n) := shell_measurable hp _ _
  have hu : ∀ᵐ y ∂μ, ∀ᶠ n in atTop, f y ≤ (E n).indicator f y := by
    filter_upwards [hz] with y hy
    filter_upwards [((tendsto_const_nhds (x := (1:ℝ))).div_atTop hR).eventually_lt_const
      (abs_pos.mpr hy), hR.eventually (eventually_ge_atTop |p y|)] with n h₁ h₂
    rw [indicator_of_mem (show y ∈ E n from ⟨h₁,h₂⟩)]
  obtain ⟨hi,ht⟩ := Kpz.Profile.Cut.Angle.integral_bound
    (f := fun n => (E n).indicator f) (K := z) hm.aestronglyMeasurable (.of_forall hf)
    (fun n => (he n).1.integrable_indicator (hE n))
    (fun n => .of_forall (Set.indicator_nonneg (fun y _ => hf y))) hu (by
      intro n
      rw [integral_indicator (hE n)]
      exact (he n).2)
  exact ⟨hi,ht⟩

theorem recover {μ : Measure Ω} {p f : Ω → ℝ} {z : ℝ}
    (hp : Measurable p) (hz : ∀ᵐ y ∂μ, p y ≠ 0) (hm : Measurable f)
    (hf : ∀ y, 0 ≤ f y)
    (hb : ∀ l H : ℝ, 0 < l → 0 < H →
      IntegrableOn f (shell p l H) μ ∧
      (∫ y in shell p l H, f y ∂μ) ≤ z ∧
      z ≤ (∫ y in shell p l H, f y ∂μ) + (A*l + 4/H)) :
    Integrable f μ ∧ (∫ y, f y ∂μ) = z := by
  let R (n : ℕ) := (n:ℝ)+1
  have hr (n : ℕ) : 0 < R n := by unfold R; positivity
  have hR : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  obtain ⟨hi,ht⟩ := recover_le (z := z) hp hz hm hf (by
    intro l H hl hH
    exact ⟨(hb l H hl hH).1,(hb l H hl hH).2.1⟩)
  have he (n : ℕ) := hb (1/R n) (R n) (by have := hr n; positivity) (hr n)
  refine ⟨hi,le_antisymm ht ?_⟩
  have hu' := (tendsto_const_nhds (x := A+4)).div_atTop hR
  have ht' := (tendsto_const_nhds (x := ∫ y, f y ∂μ)).add hu'
  rw [add_zero] at ht'
  refine ge_of_tendsto ht' (.of_forall fun n => (he n).2.2.trans (add_le_add ?_ ?_))
  · exact setIntegral_le_integral hi (.of_forall hf)
  exact le_of_eq (by ring)

end Kpz.Headline.Static

