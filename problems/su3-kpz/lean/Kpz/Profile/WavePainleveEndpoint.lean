module

public import Kpz.Profile.WavePainleveLaplace

/-!
# Exact tail constants for the two truncated Airy integrals

At either endpoint the exponential rate is strictly larger than the
rate at the interior saddle. In the stationary integral this removes
the boundary terms of the primitive. The residual factor of `y⁻³`
changes the degree of the power prefactor from one to four.
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace Kpz.Profile.Painleve

namespace Airy

variable {A B : ℝ → ℝ} {r : ℝ}

lemma cubic_kills {c : ℝ} (hc : 0 < c) (n : ℕ) :
    Tendsto (fun y : ℝ => y^n * Real.exp (-c*y^3)) atTop (𝓝 0) := by
  have ht := ((tendsto_pow_atTop (n := 3) (by decide)).const_mul_atTop hc)
  have hh := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp ht).div_const (c^n)
  rw [zero_div] at hh
  refine squeeze_zero' ?_ ?_ hh
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
    positivity
  filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
  simp only [Function.comp_apply,neg_mul,mul_pow]
  rw [mul_assoc,mul_div_cancel_left₀ _ (by positivity : c^n≠0)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (zero_le_one.trans hy)
      (by simpa using pow_le_pow_right₀ hy (by omega : 1 ≤ 3)) _)
    (Real.exp_pos _).le

def gap (r : ℝ) := 1/27-r+2*r*Real.sqrt r

private lemma surface_eq (A B : ℝ → ℝ) {y : ℝ} (hy : 0 < y) (hr : 0 ≤ r) :
    surface A B y (r*y^2) * y^4 * Real.exp (8/27*y^3) =
      (y^12 * Real.exp (-gap r*y^3)) *
      (primitive (step y) r).eval
        (Real.exp (decay (r*y^2))*A (r*y^2)/y)
        (Real.exp (decay (r*y^2))*B (r*y^2)/y^2) := by
  let v := r*y^2
  have hu : unitVariable y (r*y^2) = r := by unfold unitVariable; field_simp
  have he : Real.exp (-gap r*y^3) * Real.exp (decay v)^3 =
      tilt y v * Real.exp (8/27*y^3) := by
    rw [← Real.exp_nat_mul,tilt, ← Real.exp_add,← Real.exp_add]
    congr 1
    rw [gap,decay,show Real.sqrt v = Real.sqrt r*y by
      unfold v; rw [Real.sqrt_mul hr,Real.sqrt_sq hy.le]]
    unfold v
    push_cast
    ring
  rw [surface,hu,
    show Real.exp (decay v)*A v/y = (Real.exp (decay v)/y)*A v by ring,
    show Real.exp (decay v)*B v/y^2 = (Real.exp (decay v)/y)*(B v/y) by ring,
    Form.homogeneous,div_pow]
  rw [show Real.exp (-gap r*y^3) = tilt y v * Real.exp (8/27*y^3) / Real.exp (decay v)^3 from
    (eq_div_iff (by positivity : Real.exp (decay v)^3 ≠ 0)).mpr he]
  unfold v
  field_simp

lemma Asymptotics.endpoint (h : Asymptotics A B) (hr : r ∈ Icc (0:ℝ) (1/2))
    (hg : 0 < gap r) :
    Tendsto (fun y => surface A B y (r*y^2) * y^4 * Real.exp (8/27*y^3)) atTop (𝓝 0) := by
  obtain ⟨C,hc,hC⟩ := h.bounds
  have ha : Tendsto (fun y : ℝ => Real.exp (decay (r*y^2))*A (r*y^2)/y) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (tendsto_id.const_div_atTop C)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
    have hm := (hC (r*y^2) (mul_nonneg hr.1 (sq_nonneg y))).1
    have hq : 0 ≤ quarter (r*y^2) := Real.sqrt_nonneg _
    rw [scaledA,abs_mul,abs_of_pos (by positivity : 0 < 1+quarter (r*y^2))] at hm
    rw [sub_zero,Real.norm_eq_abs,abs_div,abs_of_pos hy]
    exact div_le_div_of_nonneg_right ((le_mul_of_one_le_right (abs_nonneg _)
      (le_add_of_nonneg_right hq)).trans hm) hy.le
  have hb : Tendsto (fun y : ℝ => Real.exp (decay (r*y^2))*B (r*y^2)/y^2) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      _ (tendsto_id.const_div_atTop (2*C))
    filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
    have hy' := zero_lt_one.trans_le hy
    have hm := (hC (r*y^2) (mul_nonneg hr.1 (sq_nonneg y))).2
    have hq : 0 ≤ quarter (r*y^2) := Real.sqrt_nonneg _
    have hq' : quarter (r*y^2) ≤ y := by
      rw [quarter,Real.sqrt_le_left hy'.le,Real.sqrt_le_left (sq_nonneg _)]
      exact (mul_le_of_le_one_left (sq_nonneg y) (by linarith [hr.2] : r≤1)).trans
        (by rw [← pow_mul]; exact pow_le_pow_right₀ hy (by decide))
    rw [scaledB,abs_div,abs_of_pos (by positivity : 0 < 1+quarter (r*y^2)),
      div_le_iff₀ (by positivity : 0 < 1+quarter (r*y^2))] at hm
    rw [sub_zero,Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < y^2)]
    change _ ≤ 2*C/y
    rw [div_le_div_iff₀ (by positivity) hy']
    refine (mul_le_mul_of_nonneg_right hm hy'.le).trans ?_
    have he := mul_le_mul_of_nonneg_left (by linarith : 1+quarter (r*y^2) ≤ 2*y) hc.le
    nlinarith [mul_le_mul_of_nonneg_right he hy'.le]
  have hs : Tendsto step atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (n := 3) (by decide))
  have hh : ContinuousAt (fun u : ℝ × ℝ × ℝ => (primitive u.1 r).eval u.2.1 u.2.2) (0,0,0) := by
    unfold primitive Form.eval combine
    fun_prop
  have ht := (cubic_kills hg 12).mul (hh.tendsto.comp (hs.prodMk_nhds (ha.prodMk_nhds hb)))
  rw [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  exact (surface_eq A B hy hr.1).symm

def colourIntegral (A B : ℝ → ℝ) (y : ℝ) := 4 * truncated A B leading y
def stationaryIntegral (A B : ℝ → ℝ) (y : ℝ) := ∫ v in (0:ℝ)..y^2/2, raw A B y v

theorem Asymptotics.two_tails (h : Asymptotics A B) :
    TwoTails (colourIntegral A B) (stationaryIntegral A B) := by
  constructor
  · have h₀ := h.leading_limit
    unfold Cubic at h₀ ⊢
    have hs := h₀.const_mul 4
    rw [show 4 * (Real.sqrt 3 / (4*Real.pi)) = Real.sqrt 3 / Real.pi by ring] at hs
    refine hs.congr' (Eventually.of_forall fun y => ?_)
    unfold colourIntegral
    ring
  have h₁ := h.endpoint (r := 0) (by norm_num) (by norm_num [gap])
  have h₂ := h.endpoint (r := 1/2) (by norm_num) (by
    have hh : 1/2 ≤ Real.sqrt (1/2) := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    unfold gap
    linarith)
  have ht := h.remainder_limit
  unfold Cubic at ht ⊢
  have hs := (h₂.sub h₁).add ht
  rw [sub_zero,zero_add] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  rw [stationaryIntegral,h.stationary_reduction hy,zero_mul,show (1:ℝ)/2*y^2 = y^2/2 by ring]
  unfold truncated step
  field_simp

/-- The errors allowed when reducing the two curvatures to Airy integrals. -/
def SmallError (f g : ℝ → ℝ) : Prop :=
  ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ᶠ y in atTop, |f y - g y| ≤ C * Real.exp (-(8/27+η)*y^3)

lemma SmallError.transfer {f g : ℝ → ℝ} {n : ℕ} {c : ℝ}
    (h : SmallError f g) (hg : Cubic g n (8/27) c) : Cubic f n (8/27) c := by
  obtain ⟨C,η,hC,hη,he⟩ := h
  have hs : Tendsto (fun y => (f y - g y) * y^n * Real.exp (8/27*y^3)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht := (cubic_kills hη n).const_mul C
    rw [mul_zero] at ht
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
    filter_upwards [eventually_gt_atTop (0:ℝ),he] with y hy hb
    rw [sub_zero,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _),
      abs_of_pos (by positivity : 0 < y^n)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by positivity :
      (0:ℝ) ≤ y^n)) (Real.exp_pos _).le).trans_eq ?_
    rw [show -η*y^3 = -(8/27+η)*y^3 + 8/27*y^3 by ring,Real.exp_add]
    ring
  unfold Cubic at hg ⊢
  have ht := hs.add hg
  rw [zero_add] at ht
  exact ht.congr' (Eventually.of_forall fun _ => by ring)

theorem Asymptotics.tails_of_reduction (h : Asymptotics A B) {F G : ℝ → ℝ}
    (hf : SmallError F (colourIntegral A B)) (hg : SmallError G (stationaryIntegral A B)) :
    TwoTails F G :=
  ⟨hf.transfer h.two_tails.colour,hg.transfer h.two_tails.stationary⟩

theorem Asymptotics.separation (h : Asymptotics A B) {F G : ℝ → ℝ}
    (hf : SmallError F (colourIntegral A B)) (hg : SmallError G (stationaryIntegral A B))
    (hm : Measurable F) (hn : Measurable G) {a : ℝ} (ha : 0 < a) :
    (law G 1).map (fun x => a*x) ≠ law F 2 :=
  (h.tails_of_reduction hf hg).no_dilation hm hn ha

end Airy

end Kpz.Profile.Painleve
