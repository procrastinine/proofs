import Kpz.ModeExclusion.Spin

/-!
# Ballistic averages of the spin covariance

In a window of width t, observations separated by time ct have
the same leading spin covariance as at time zero. When the kernel
is squared the window average tends to zero, uniformly in the sense
that the center may follow any path.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion



namespace SpinScale

variable {C : Kernel} {f D : ℝ → ℝ} {r M c : ℝ}
    (h : SpinScale C f D) (hr : BoundedSpin C r M)
include h

lemma scaled (hc : 0 < c) : Tendsto (fun t => D (c*t)/t) atTop (𝓝 0) := by
  have ht := Tendsto.const_mul_atTop hc (tendsto_id (α:=ℝ))
  have e := (h.sublinear.comp ht).mul_const c
  rw [zero_mul] at e
  refine e.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht'
  dsimp only [Function.comp_apply,id]
  field_simp

include hr

theorem average (hc : 0 < c) :
    Tendsto (fun t => flat.sample 0 t (C (c*t))) atTop (𝓝 (∫ x, C 0 x)) := by
  let u := fun t : ℝ => fun z : ℝ × ℝ => overlap ((z.2+D (c*t)*z.1-0)/t)
  have hu (t : ℝ) : Measurable (u t) :=
    overlap_continuous.measurable.comp
      (show Measurable (fun z : ℝ × ℝ => (z.2+D (c*t)*z.1-0)/t) by fun_prop)
  have ht (z : ℝ × ℝ) : Tendsto (fun t => u t z) atTop (𝓝 1) := by
    have hz : Tendsto (fun t => (z.2+D (c*t)*z.1-0)/t) atTop (𝓝 0) := by
      have h₁ : Tendsto (fun t : ℝ => z.2/t) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h₂ := h₁.add ((h.scaled hc).mul_const z.1)
      rw [zero_mul,add_zero] at h₂
      exact h₂.congr fun t => by ring
    have ho := (overlap_continuous.tendsto (0:ℝ)).comp hz
    rw [show overlap 0 = 1 by simp [overlap]] at ho
    exact ho
  have hw := (h.profile hr).weighted_limit (u:=u) (M:=1) (Eventually.of_forall hu)
    (Eventually.of_forall fun _ _ => overlap_bound _) ht
  rw [one_mul] at hw
  refine hw.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht'
  have hp := mul_pos hc ht'
  have he := h.covariance _ hp
  rw [flat_sample ht' _ (hr.measured _ hp.le) ((h.profile hr).integrable he) (hr.bound _ hp.le)]
  exact ((h.profile hr).weighted he (K:=fun x => overlap ((x-0)/t))
    (overlap_continuous.measurable.comp (by fun_prop)) (M:=1) (fun _ => overlap_bound _)).symm

theorem square (hc : 0 < c) (a : ℝ → ℝ) :
    Tendsto (fun t => flat.sample (a t) t (fun x => C (c*t) x ^ 2)) atTop (𝓝 0) := by
  let K := fun t x => overlap ((x-a t)/t) * C (c*t) x
  let u := fun t : ℝ => fun z : ℝ × ℝ => K t (z.2+D (c*t)*z.1)
  have hm (t : ℝ) (ht : 0 < t) : Measurable (K t) :=
    (overlap_continuous.measurable.comp
      (show Measurable (fun x => (x-a t)/t) by fun_prop)).mul (hr.measured _ (mul_pos hc ht).le)
  have hb (t : ℝ) (ht : 0 < t) (x : ℝ) : ‖K t x‖ ≤ M := by
    rw [show K t x = _ * C (c*t) x from rfl,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (overlap_bound _)).trans
      (by rw [Real.norm_eq_abs]; exact hr.bound _ (mul_pos hc ht).le _)
  have ht (z : ℝ × ℝ) : Tendsto (fun t => u t z) atTop (𝓝 0) := by
    have hl := (h.moving hr z.2 z.1).comp (Tendsto.const_mul_atTop hc tendsto_id)
    refine squeeze_zero_norm' (Eventually.of_forall fun t => ?_) hl.norm
    unfold u K
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (overlap_bound _)
  have hw := (h.profile hr).weighted_limit (u:=u) (M:=M)
    ((eventually_gt_atTop (0:ℝ)).mono fun t h => (hm t h).comp
      (show Measurable (fun z : ℝ × ℝ => z.2+D (c*t)*z.1) by fun_prop))
    ((eventually_gt_atTop (0:ℝ)).mono fun t h _ => hb t h _) ht
  rw [zero_mul] at hw
  refine hw.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht'
  have hp := mul_pos hc ht'
  have he := h.covariance _ hp
  have hi := (h.profile hr).integrable he
  have hsq : Integrable (fun x => C (c*t) x^2) := by
    simp only [sq]
    exact hi.mul_bdd hi.aestronglyMeasurable (c:=M) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact hr.bound _ hp.le _)
  have hbound : ∀ x, |C (c*t) x^2| ≤ M^2 := fun x => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hr.bound _ hp.le _) _
  rw [flat_sample ht' _ ((hr.measured _ hp.le).pow_const 2) hsq hbound]
  refine ((h.profile hr).weighted he (hm t ht') (hb t ht')).symm.trans ?_
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [K,sq,mul_assoc]

end SpinScale
end Kpz.ModeExclusion
