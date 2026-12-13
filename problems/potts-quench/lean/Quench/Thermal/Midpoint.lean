module

public import Quench.Thermal.Phase

/-!
# Analyticity from midpoint spectral tails

Separate exponential moments of momentum and energy dominate the
joint transform wherever the sum of the two exponential rates is
less than π. Comparing the larger of the two absolute coordinates
avoids any loss in the width of the open strip.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped Real

namespace Quench.Thermal

def ExponentialMoments (ν : Measure Lab) (e : Lab → ℝ) : Prop :=
  ∀ a ∈ Ioo 0 π, Integrable (fun q => Real.exp (a * |e q|)) ν

def MidpointTails (ν : Measure Lab) : Prop :=
  ExponentialMoments ν Prod.fst ∧ ExponentialMoments ν Prod.snd

def midpointWave (z w : ℂ) (q : Lab) :=
  exp ((q.1*I)*z + (π-w)*q.2)

def midpoint (ν : Measure Lab) (z w : ℂ) := ∫ q, midpointWave z w q ∂ν

def MidpointPair (ν : Measure Lab) (C : ℝ → ℝ → ℝ) : Prop :=
  ∀ r : ℝ, r ≠ 0 → ∀ θ ∈ Ioo 0 (2*π), midpoint ν r θ = ↑(C r θ)

def majorant (a : ℝ) (q : Lab) := Real.exp (a*|q.1|) + Real.exp (a*|q.2|)

variable {ν : Measure Lab} {C : ℝ → ℝ → ℝ} {V : ℝ → ℂ → ℂ}
    {a : ℝ} {z w : ℂ}

theorem midpointWave_norm (z w : ℂ) (q : Lab) :
    ‖midpointWave z w q‖ = Real.exp (-(q.1*z.im) + (π-w.re)*q.2) := by
  simp [midpointWave,norm_exp,mul_re,mul_im]

theorem midpointWave_bound (h : |z.im| + |π-w.re| ≤ a) (q : Lab) :
    ‖midpointWave z w q‖ ≤ majorant a q := by
  rw [midpointWave_norm,majorant]
  have he : -(q.1*z.im) + (π-w.re)*q.2 ≤ |z.im| * |q.1| + |π-w.re| * |q.2| := by
    rw [mul_comm |z.im|,← abs_mul,← abs_mul]
    exact add_le_add (neg_le_abs _) (le_abs_self _)
  rcases le_total |q.1| |q.2| with hq|hq
  · refine (Real.exp_le_exp.mpr (he.trans ?_)).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
    exact (add_le_add (mul_le_mul_of_nonneg_left hq (abs_nonneg _)) le_rfl).trans
      (by rw [← add_mul];exact mul_le_mul_of_nonneg_right h (abs_nonneg _))
  · refine (Real.exp_le_exp.mpr (he.trans ?_)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hq (abs_nonneg _))).trans
      (by rw [← add_mul];exact mul_le_mul_of_nonneg_right h (abs_nonneg _))

theorem MidpointTails.majorant_integrable (h : MidpointTails ν) (ha : a ∈ Ioo 0 π) :
    Integrable (majorant a) ν := (h.1 a ha).add (h.2 a ha)

theorem MidpointTails.analytic (h : MidpointTails ν) {u v : ℂ → ℂ}
    (hu : AnalyticAt ℂ u z) (hv : AnalyticAt ℂ v z)
    (hw : |(u z).im| + |π-(v z).re| < π) :
    AnalyticAt ℂ (fun t => midpoint ν (u t) (v t)) z := by
  obtain ⟨a,ha,ha'⟩ := exists_between hw
  have hp : 0 < a := lt_of_le_of_lt (by positivity) ha
  have hc : ContinuousAt (fun t => |(u t).im| + |π-(v t).re|) z := by
    have := hu.continuousAt
    have := hv.continuousAt
    fun_prop
  refine analytic_integral (F := fun t => midpointWave (u t) (v t))
    (fun _ => by unfold midpointWave;fun_prop) (h.majorant_integrable ⟨hp,ha'⟩) ?_
  filter_upwards [hu.eventually_analyticAt,hv.eventually_analyticAt,
    hc.tendsto.eventually (gt_mem_nhds ha)] with t ht hu hv
  intro q
  refine ⟨?_,midpointWave_bound hv.le q⟩
  have := ht.differentiableAt
  have := hu.differentiableAt
  unfold midpointWave
  fun_prop

theorem MidpointPair.spatial_strip (h : MidpointPair ν C) (ht : MidpointTails ν)
    (he : Represents V C) (hc : ∀ r, C (-r) = C r) : SpatialStrip V := by
  intro θ hθ
  refine ⟨fun z => midpoint ν z θ,fun z hz => ?_,fun r hr => ?_⟩
  · exact ht.analytic (u := id) (v := fun _ => θ) analyticAt_id analyticAt_const
      (by change |z.im| + |π-θ| < π;unfold width at hz;linarith)
  · dsimp only
    rw [h r hr θ hθ,he θ hθ _ (abs_pos.mpr hr)]
    rcases le_total r 0 with h|h
    · rw [abs_of_nonpos h,hc]
    · rw [abs_of_nonneg h]

theorem MidpointPair.angular_strip (h : MidpointPair ν C) (ht : MidpointTails ν) :
    AngularStrip (C 1) := by
  let a := π/2
  have ha : a ∈ Ioo 0 π := ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
  have hi := ht.majorant_integrable ha
  refine ⟨midpoint ν (↑(1:ℝ)),fun z hz => ?_,h 1 one_ne_zero,
    ∫ q, majorant a q ∂ν,integral_nonneg (fun q => by unfold majorant;positivity),fun z hz => ?_⟩
  · refine ht.analytic (u := fun _ => ↑(1:ℝ)) (v := id) analyticAt_const analyticAt_id ?_
    simp only [ofReal_im,abs_zero,zero_add,id_eq,abs_lt]
    constructor <;> linarith [hz.1,hz.2]
  · refine norm_integral_le_of_norm_le hi (ae_of_all _ fun q => midpointWave_bound ?_ q)
    simp only [ofReal_im,abs_zero,zero_add,abs_le,a]
    constructor <;> linarith [hz.1,hz.2]

end Quench.Thermal
end
