import Kpz.Profile.WaveStepWindow
import Kpz.Profile.WaveStepStrong
import Kpz.Profile.WaveStepMass

/-!
# The charge in a shrinking window

Averaging the location of an interval of length twice its displacement gives
a probe for the atom at frequency zero. The error in this probe depends on
the width of the averaging interval through the square root of its length.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set FourierTransform
open scoped Topology ENNReal

namespace Kpz.Profile.Step

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ : ProbabilityMeasure ℝ}
variable {δ : ℝ}

theorem Convergence.windowAt_rate (h : Convergence q (profile μ) δ)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (hp : Integrable (profile μ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, t ≠ 0 → ∀ a : ℝ, 0 < a → ∀ x : ℝ,
      |windowAt (ct q t) (|t|^(2/3:ℝ)) a x - windowAverage (profile μ) a x| ≤
        C / √(a * |t|^(δ/2)) := by
  obtain ⟨C,hC,he,_⟩ := h.lp 2 le_rfl
  refine ⟨2*C,by positivity,?_⟩
  intro t ht' a ha x
  refine (windowAt_error (charge_mass hH h0 ht t) (charge_first ht t) ha hp
    (he t ht') (by positivity) x).trans_eq ?_
  rw [Real.sqrt_mul ha.le,Real.sqrt_eq_rpow (|t|^(δ/2)),← Real.rpow_mul (abs_nonneg _),
    show -δ/(2*2) = -(δ/2*(1/2)) by ring,Real.rpow_neg (abs_nonneg _)]
  ring

theorem Convergence.window_rate (h : Convergence q (profile μ) δ)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (hp : Integrable (profile μ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, t ≠ 0 → ∀ a : ℝ, 0 < a →
      |window (ct q t) (|t|^(2/3:ℝ)) a - windowLimit μ a| ≤
        C / √(a * |t|^(δ/2)) := by
  obtain ⟨C,hC,he⟩ := h.windowAt_rate hH h0 ht hp
  exact ⟨C,hC,fun t ht' a ha => by
    rw [window,← windowAverage_zero μ ha hp]
    exact he t ht' a ha 0⟩

theorem Convergence.residual (h : Convergence q (profile μ) δ)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (hp : Integrable (profile μ))
    {ι : Type*} {l : Filter ι} {t a : ι → ℝ} (ht' : ∀ᶠ i in l, t i ≠ 0)
    (ha : Tendsto a l (𝓝[>] 0)) (hw : Tendsto (fun i => a i * |t i|^(δ/2)) l atTop) :
    Tendsto (fun i => window (ct q (t i)) (|t i|^(2/3:ℝ)) (a i)) l
      (𝓝 ((μ : Measure ℝ).real {0})) := by
  obtain ⟨C,_,he⟩ := h.window_rate hH h0 ht hp
  have hb : Tendsto (fun i => window (ct q (t i)) (|t i|^(2/3:ℝ)) (a i) -
      windowLimit μ (a i)) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop
      (Real.tendsto_sqrt_atTop.comp hw))
    filter_upwards [ht',ha.eventually self_mem_nhdsWithin] with i hi hai
    rw [Real.norm_eq_abs]
    exact he _ hi _ hai
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using
    hb.add ((windowLimit_tendsto μ).comp ha)

end Kpz.Profile.Step
