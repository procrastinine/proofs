module

public import Quench.Rapidities.Dressed

/-!
# Recovering the dressed primitive before assuming integrability of the discrepancy
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

variable {D : ℝ → ℝ}

theorem convolve_bounded (hr : Integrable R) (hm : Measurable D)
    (hb : ∀ x, ‖D x‖ ≤ 1) (t : ℝ) : Integrable (fun y => R (t-y)*D y) :=
  (hr.comp_sub_left t).mul_bdd hm.aestronglyMeasurable (.of_forall hb)

theorem convolution_rectangle (hr : Integrable R) (hr' : Measurable R)
    (hm : Measurable D) (hb : ∀ x, ‖D x‖ ≤ 1) (a b : ℝ) :
    Integrable (fun w : ℝ × ℝ => R (w.1-w.2)*D w.2)
      ((volume.restrict (Set.Ioc a b)).prod volume) := by
  have hi := integrable_prod_iff (μ := volume.restrict (Set.Ioc a b)) (ν := volume)
    (((hr'.comp (measurable_fst.sub measurable_snd)).mul
      (hm.comp measurable_snd)).aestronglyMeasurable)
  refine hi.mpr ⟨.of_forall (fun t => convolve_bounded hr hm hb t),?_⟩
  have he : IntegrableOn (fun _t => ∫ y, ‖R y‖) (Set.Ioc a b) volume :=
    integrableOn_const (by simp)
  refine he.mono' ?_ (.of_forall fun t => ?_)
  · have hh : Measurable (fun w : ℝ × ℝ => ‖R (w.1-w.2) * D w.2‖) :=
      ((hr'.comp (measurable_fst.sub measurable_snd)).mul (hm.comp measurable_snd)).norm
    exact hh.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  change ‖∫ y, ‖R (t-y)*D y‖‖ ≤ ∫ y, ‖R y‖
  rw [norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  rw [← integral_sub_left_eq_self (fun y => ‖R y‖) volume t]
  exact integral_mono (convolve_bounded hr hm hb t).norm (hr.comp_sub_left t).norm
    (fun _ => norm_product_one le_rfl (hb _))

theorem convolution_top (hr : Integrable R) (hm : Measurable D)
    (hb : ∀ x, ‖D x‖ ≤ 1) (ht : Tendsto D atTop (𝓝 0)) :
    Tendsto (fun t => ∫ y, R (t-y)*D y) atTop (𝓝 0) := by
  simp_rw [convolution_flip D R]
  have he : (0:ℝ) = ∫ _x : ℝ, (0:ℝ) := by simp
  rw [he]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖R x‖) ?_ ?_ hr.norm ?_
  · exact .of_forall fun t => hr.aestronglyMeasurable.mul
      (hm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  · exact .of_forall fun t => .of_forall fun x => norm_product_one le_rfl (hb _)
  refine .of_forall fun x => ?_
  have hl : Tendsto (fun t => t-x) atTop atTop := by
    simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_right _ _ tendsto_id
  simpa only [mul_zero,Function.comp_apply] using (ht.comp hl).const_mul (R x)

theorem convolution_increment (hr : Integrable R) (hd : Differentiable ℝ R)
    (hi : Integrable (deriv R)) (hm : Measurable D) (hb : ∀ x, ‖D x‖ ≤ 1) (hab : a ≤ b) :
    (∫ t in Set.Ioc a b, remainder R D t) =
      (∫ y, R (b-y)*D y) - (∫ y, R (a-y)*D y) := by
  have ht := convolution_rectangle hi (measurable_deriv R) hm hb a b
  have he (y : ℝ) : (∫ t in Set.Ioc a b, deriv R (t-y)*D y) = R (b-y)*D y-R (a-y)*D y := by
    rw [integral_mul_const,← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => (hd _).hasDerivAt.comp_sub_const t y)
        (hi.comp_sub_right _).intervalIntegrable,sub_mul]
  unfold remainder
  rw [← integral_prod _ ht,integral_prod_symm _ ht]
  simp_rw [he]
  rw [integral_sub (convolve_bounded hr hm hb b) (convolve_bounded hr hm hb a)]

theorem dressed_from_tail {L : ℝ} (hr : Integrable R) (hd : Differentiable ℝ R)
    (hi : Integrable (deriv R)) (hm : Measurable D) (hb : ∀ x, ‖D x‖ ≤ 1)
    (ht : Tendsto D atTop (𝓝 0)) (hz : Tendsto z atTop (𝓝 (L/4)))
    (hs : ∀ t, HasDerivAt z (L*density t + remainder R D t) t) (x : ℝ) :
    z x = L*cumulative x + ∫ y, R (x-y) * D y := by
  let G (x : ℝ) := ∫ y, R (x-y) * D y
  have ht' : Tendsto G atTop (𝓝 0) := convolution_top hr hm hb ht
  have hh : Tendsto (fun b => z b - L*cumulative b - G b) atTop (𝓝 0) := by
    convert (hz.sub (cumulative_top.const_mul L)).sub ht' using 2
    ring
  have he : ∀ᶠ b in atTop, z b - L*cumulative b - G b = z x - L*cumulative x - G x := by
    filter_upwards [eventually_ge_atTop x] with b hxb
    have hu : IntegrableOn (remainder R D) (Set.Ioc x b) :=
      (convolution_rectangle hi (measurable_deriv R) hm hb x b).integral_prod_left
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x) (b := b)
      (fun t _ => hs t) ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxb).mpr
        ((density_integrable.const_mul L).integrableOn.add hu))
    rw [intervalIntegral.integral_of_le hxb,
      integral_add (density_integrable.const_mul _).integrableOn hu,
      integral_const_mul,← intervalIntegral.integral_of_le hxb,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => cumulative_deriv t)
        density_integrable.intervalIntegrable,convolution_increment hr hd hi hm hb hxb] at he
    unfold G
    linarith
  have h := tendsto_nhds_unique (hh.congr' he) tendsto_const_nhds
  unfold G at h
  linarith

end Quench.Bethe
end
