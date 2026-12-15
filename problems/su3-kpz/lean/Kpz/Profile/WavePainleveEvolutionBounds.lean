module

public import Kpz.Profile.WavePainleveEvolutionMoments

/-!
# Bounds for integration in the auxiliary coordinate

Comparing the signed difference of the two squares to the
nondecreasing product controls the square of the density. The other
term needed at the stationary endpoint has a bounded primitive.
-/

@[expose] public section

noncomputable section

open Set Real Filter MeasureTheory
open scoped Topology

namespace Kpz.Profile.Painleve.Evolution

variable (T : Tilt)

private lemma column_bound {b : ℝ} (hb : 0 ≤ b) (z : ℝ) :
    T.q z * (T.X b z^2 - T.Y b z^2) ≤ b * T.P b z := by
  rcases hb.eq_or_lt with hb|hb
  · subst b
    simp [T.cap_zero]
  have hd := T.pair hb.le
  have hl : Tendsto (fun u => T.X b u) atBot (𝓝 0) := by
    apply squeeze_zero hd.left hd.growth
    have h := tendsto_atBot_add_const_right _ (-(b^3/6))
      ((tendsto_id.atBot_mul_const hb).atBot_div_const (by norm_num : (0:ℝ) < 2))
    simpa only [phase,sub_eq_add_neg,id_eq,Function.comp_def] using tendsto_exp_atBot.comp h
  have hp : Tendsto (T.P b) atBot (𝓝 0) := by
    have h := Schur.distribution_left T b
    change Tendsto (T.P |b|) atBot (𝓝 0) at h
    rwa [abs_of_pos hb] at h
  have hq := (hp.const_mul b).sub ((hl.pow 2).const_mul (T.q z))
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at hq
  apply sub_nonneg.mp
  apply le_of_tendsto hq
  filter_upwards [eventually_le_atBot z] with u hu
  have hh : b*T.P b u - T.q z*T.X b u^2 ≤
      b*T.P b u - T.q z*(T.X b u^2-T.Y b u^2) :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left
      (sub_le_self _ (sq_nonneg _)) (T.scalar.positive z).le) _
  apply hh.trans
  apply growing (f:=fun w => b*T.P b w - T.q z*(T.X b w^2-T.Y b w^2)) hu
  intro w hw
  have hf := ((hd.first w).pow 2).sub ((hd.second w).pow 2)
  refine ⟨_,((hd.product w).const_mul b).sub (hf.const_mul (T.q z)),?_⟩
  norm_num
  linarith only [mul_nonneg (mul_nonneg hb.le (sub_nonneg.mpr (T.scalar.decreasing hw.2)))
    (add_nonneg (sq_nonneg (T.X b w)) (sq_nonneg (T.Y b w)))]

theorem p_bound {b : ℝ} (hb : 0 ≤ b) (z : ℝ) :
    T.p b z ≤ (2*T.q z + b)*T.P b z := by
  have hd := T.pair hb
  have he := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hd.ordered T.scalar hb z) (hd.right z))
    (T.scalar.positive z).le
  have h := column_bound T hb z
  unfold Tilt.p Tilt.P at *
  linarith only [he,h]

variable {t : ℝ} (ht : 0 < t) (x : ℝ)
include ht

theorem rho_square : Integrable (fun r => rho T t x r^2) := by
  have ha := a_pos ht
  have hi := (spin_readout T ht x).1.const_mul (a t)
  have hj := (rho_mass T ht x).1.const_mul ((1+|y t x|)/a t)
  refine (hi.add hj).mono' ((rho_continuous T x t).pow 2).aestronglyMeasurable
    (.of_forall fun r => ?_)
  simp only [norm_of_nonneg (sq_nonneg _),Pi.add_apply]
  have hp := T.scalar.positive (s t x r)
  have h : rho T t x r ≤ a t*Q T t x r + (1+|y t x|)/a t := by
    have hv := (p_bound T (abs_nonneg (y t x)) (s t x r)).trans
      (mul_le_of_le_one_right (by positivity) (U_le T x r t))
    rw [rho,Q]
    field_simp
    linarith only [hv,sq_nonneg (T.q (s t x r)-1)]
  linarith only [mul_le_mul_of_nonneg_right h (rho_nonneg T ht x r)]

theorem g_left : Tendsto (g T t x) atBot (𝓝 0) := by
  have h := ((T.cumulative (abs_nonneg (y t x))).left.comp (s_left ht x)).const_mul (a t)
  rwa [mul_zero] at h

theorem g_baseline (r : ℝ) : r ≤ g T t x r := by
  have ha := a_pos ht
  have hb := (T.cumulative (abs_nonneg (y t x))).baseline (T.pair (abs_nonneg _))
    T.scalar (s t x r)
  rw [sq_abs,s,add_sub_cancel_right] at hb
  exact (div_le_iff₀' ha).mp hb

theorem g_right : Tendsto (g T t x) atTop atTop :=
  tendsto_atTop_mono (g_baseline T ht x) tendsto_id

theorem bounded_primitive : Integrable (fun r => (1/(1+g T t x r))^2 * U T t x r) ∧
    (∫ r, (1/(1+g T t x r))^2 * U T t x r) = 1 := by
  have hn (z : ℝ) : 0 < 1+g T t x z := by have := g_pos T ht x z; positivity
  have hg : Continuous (g T t x) := continuous_iff_continuousAt.mpr fun z =>
    (g_auxiliary T ht x z).continuousAt
  have hu : Continuous (U T t x) := continuous_iff_continuousAt.mpr fun z =>
    (U_auxiliary T x z t).continuousAt
  apply Schur.derivative_mass (p:=fun z => 1-(1+g T t x z)⁻¹)
  · exact ((continuous_const.div (continuous_const.add hg)
      (fun z => (hn z).ne')).pow 2).mul hu
  · exact fun z => mul_nonneg (sq_nonneg _) (U_pos T x z t).le
  · intro z
    refine ((((g_auxiliary T ht x z).const_add 1).inv (hn z).ne').const_sub 1).congr_deriv ?_
    rw [one_div,inv_pow]
    ring
  · simpa using ((((g_left T ht x).const_add (1:ℝ)).inv₀ (by norm_num)).const_sub 1)
  simpa using ((tendsto_atTop_add_const_left _ (1:ℝ)
    (g_right T ht x)).inv_tendsto_atTop.const_sub 1)

end Kpz.Profile.Painleve.Evolution
