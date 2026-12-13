import Kpz.Headline.TraceWeakPacket
import Kpz.Headline.TracePhaseOrigin

/-!
# Positive powers at zero rapidity

For the initial spectral coordinate one needs repeated products at the
same rapidity. Their errors are tested as functions on the compact product,
so no regularity at a collision of physical row labels is required.
-/

noncomputable section

open Real Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory ComplexConjugate

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.LaxFamily Kpz.Transport Kpz.Rows.Gate
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock Kpz.Profile.UniformColour.Certificate.Clock.Data

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}
  {d n m : ℕ} [NeZero d] {S : Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {J : JointRows hS q Q κ}

lemma chart_limit_scaled (p : ℝ) : Tendsto (fun N => N^2 * chart N p) atTop (𝓝 p) := by
  by_cases hp : p = 0
  · simp [hp,chart]
  have ht : Tendsto (fun N : ℝ => p/(2*N^2)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (show 2 ≠ 0 by decide)).const_mul_atTop (by norm_num)),?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with N hN
    exact div_ne_zero hp (by positivity)
  have hs := ((hasDerivAt_arctan 0).tendsto_slope.comp ht).const_mul p
  simp only [zero_pow (by decide : 2 ≠ 0),add_zero,div_one,mul_one] at hs
  apply hs.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with N hN
  simp only [Function.comp_apply,slope_def_field,arctan_zero,sub_zero,chart]
  field_simp

def repeated (a : Fin (d-1)) (r : Fin m → ℝ) (k : Fin m → ℕ)
    {Y : Type*} (f : Y → Fin (d-1) → ℝ × ℝ → ℂ) (y : Y) :=
  ∏ i, f y a (r i,0) ^ k i

omit [NeZero d] in
lemma repeated_unit (a : Fin (d-1)) (r : Fin m → ℝ) (k : Fin m → ℕ)
    {Y : Type*} {f : Y → Fin (d-1) → ℝ × ℝ → ℂ} (hu : ∀ y i z, ‖f y i z‖ = 1) (y : Y) :
    ‖repeated a r k f y‖ = 1 := by
  simp [repeated,norm_prod,hu]

omit [NeZero d] in
lemma repeated_measurable (a : Fin (d-1)) (r : Fin m → ℝ) (k : Fin m → ℕ)
    {Y : Type*} [MeasurableSpace Y] {f : Y → Fin (d-1) → ℝ × ℝ → ℂ}
    (hm : ∀ i z, Measurable (fun y => f y i z)) : Measurable (repeated a r k f) :=
  Finset.measurable_prod _ fun i _ => (hm a (r i,0)).pow_const _

def translation (t N p : ℝ) := phase (-(t*N^2 * chart N p))

lemma translation_measurable (t N : ℝ) : Measurable (translation t N) := by
  unfold translation phase chart
  fun_prop

lemma translation_limit (t p : ℝ) :
    Tendsto (fun N => translation t N p) atTop (𝓝 (phase (t*(-p)))) := by
  have hc : Continuous phase := by unfold phase; fun_prop
  simpa only [Function.comp_def,translation,mul_neg,mul_assoc] using
    (hc.tendsto _).comp (((chart_limit_scaled p).const_mul t).neg)

variable [IsMarkovKernel κ]

theorem State.spatial (C : State J) (a : Fin (d-1)) (r : Fin m → ℝ) (k : Fin m → ℕ)
    {t ε : ℝ} (he : ∀ᶠ N : ℝ in atTop,
      Integrable (fun y => ‖repeated a r k (modes J N) y-translation t N y.1‖^2)
        (momentumMeasure ⊗ₘ chartKernel κ N) ∧
      (∫ y, ‖repeated a r k (modes J N) y-translation t N y.1‖^2
        ∂momentumMeasure ⊗ₘ chartKernel κ N) ≤ ε) :
    Integrable (fun y => ‖repeated a r k field y-phase (t*(-Views.momentum y))‖^2) C.ν ∧
      (∫ y, ‖repeated a r k field y-phase (t*(-Views.momentum y))‖^2 ∂C.ν) ≤ ε := by
  let := C.proper
  have hm (N : ℝ) : Measurable (repeated a r k (modes J N)) :=
    repeated_measurable (f := modes J N) a r k (fun i z => modes_eval J N (i,z))
  refine Chord.transfer C.large measurable_fst
    (ν := fun N => momentumMeasure ⊗ₘ chartKernel κ N)
    (fun N => Measure.fst_compProd _ _) Views.momentum_measurable C.distribution C.nonzero
    hm (fun N => repeated_unit a r k (modes_unit J N))
    (repeated_measurable a r k field_measurable) (repeated_unit a r k field_unit)
    (G := fun p => phase (t*(-p))) (by unfold phase; fun_prop)
    (fun _ => Complex.norm_exp_I_mul_ofReal _) (translation_measurable t)
    (fun _ _ => Complex.norm_exp_I_mul_ofReal _) (translation_limit t) ?_ he
  intro f g hf hg
  have hc : Continuous (fun z : Fin m → ℂ => f (∏ i, z i ^ k i)) :=
    hf.comp (continuous_finsetProd _ fun i _ => (continuous_apply i).pow _)
  exact C.cylinder (fun i => (a,r i,0)) hc hg

end Kpz.Headline.Static
