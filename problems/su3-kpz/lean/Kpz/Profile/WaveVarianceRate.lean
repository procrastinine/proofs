import Kpz.Profile.WaveVariance
import Kpz.Profile.WaveFrequencyPower

/-!
# Convergence of the two variances

Multiplication by the bounded charge response preserves the integral
estimate for the normalized wave. To replace the multiplier itself we
use the quadratic bound on the error at small momentum and the decay
of the limiting wave at large momentum.
-/

noncomputable section
open Real Matrix MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Nonlinear

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum Kpz.CurrentBound
open Kpz.Lax Kpz.LaxFamily

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ}

variable {G : ℝ → ℝ}

lemma half_integral {f : ℝ → ℝ} (he : Function.Even f) :
    (∫ x, f x) = 2 * ∫ x in Ioi 0, f x := by
  rw [← integral_comp_abs]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rcases abs_cases x with ⟨hx,_⟩|⟨hx,_⟩
  · rw [hx]
  rw [hx,he x]

lemma weight_cancel (f : ℝ → ℝ) :
    (∫ x in Ioi 0, (x^2*f x)*weight 1 x) = ∫ x in Ioi 0, f x := by
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have h : 0 < x := hx
  rw [weight,abs_of_pos h,show (-1-1:ℝ) = -2 by norm_num,Real.rpow_neg h.le,Real.rpow_two]
  field_simp

lemma response_product_error (h : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    {C N c : ℝ} (hn : 0 < N)
    (he : ∀ p, |sampled q N p - response G p| ≤ p^2 * (C * N^(-c))) :
    |(∫ p, combined (sampled q N) G p) - ∫ p, combined (response G) G p| ≤
      2 * (2*C+4) * N^(-(c/2)) := by
  let F := fun p => combined (sampled q N) G p - combined (response G) G p
  have hF (p : ℝ) : |F p| = |sampled q N p - response G p| * G p := by
    rw [show F p = (sampled q N p - response G p)*G p by unfold F combined;ring,
        abs_mul,abs_of_nonneg (h.nonneg p)]
  have heven : Function.Even F := by
    intro p
    have hs : sampled q N (-p) = sampled q N p := by
      simp [sampled,chargeCos,neg_div,neg_mul]
    simp only [F,combined,hs,response,neg_sq,h.even hd hH h0 ht p]
  have hi := h.integrable hd hH h0 ht
  have hc := sampled_continuous hd hH h0 ht N
  have hR := h.response_continuous
  have hG := h.continuous
  have hm : Measurable fun p => p^2 * F p := by unfold F combined; fun_prop
  have hs (p : ℝ) (_ : 0 < p) : |p^2*F p| ≤ 2*C*N^(-c)*p^(2:ℝ) := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _),hF,Real.rpow_two]
    have hpos : 0 ≤ C*N^(-c) := by simpa using (abs_nonneg _).trans (he 1)
    calc
      _ ≤ p^2*(p^2*(C*N^(-c))*G p) := by
        gcongr
        · exact h.nonneg p
        exact he _
      _ = (p^2*G p) * (C*N^(-c))*p^2 := by ring
      _ ≤ 2 * (C*N^(-c))*p^2 := by
        gcongr
        exact h.quadratic_bound hd hH h0 ht _
      _ = _ := by ring
  have hl (p : ℝ) (_ : 0 < p) : |p^2*F p| ≤ 4 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _),hF,mul_left_comm]
    have hb := (abs_sub (sampled q N p) (response G p)).trans
      (add_le_add (sampled_bound hd hH h0 ht _ _) (h.response_bounds hd hH h0 ht p))
    exact (mul_le_mul hb (h.quadratic_bound hd hH h0 ht _) (mul_nonneg (sq_nonneg _)
      (h.nonneg p)) (by norm_num)).trans_eq (by norm_num)
  have hk := (Frequency.weighted_rate hm (by positivity : 0 < N^(-c)) zero_lt_one
    (by norm_num : (1:ℝ) < 2) hs hl).2
  rw [weight_cancel,← Real.rpow_mul hn.le,show -c*(1/2) = -(c/2) by ring] at hk
  rw [← integral_sub (integrable_combined hc (sampled_bound hd hH h0 ht N) hi)
    (integrable_combined hR (h.response_bounds hd hH h0 ht) hi),half_integral heven,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

lemma paired_error (h : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) :
    ∃ A η : ℝ, 0 < A ∧ 0 < η ∧ ∀ᶠ N : ℝ in atTop,
      |(∫ p, wave q N p) - ∫ p, G p| ≤ A*N^(-η) ∧
      |(∫ p, combined (sampled q N) (wave q N) p) - ∫ p, combined (response G) G p|
        ≤ A*N^(-η) := by
  obtain ⟨a,B,ha,hB,he⟩ := h.rate
  obtain ⟨b,C,hb,hC,hf⟩ := h.response_rate hd hH h0 ht
  let A := (B+10)*π
  let D := 2*(2*C+4)
  let η := min (a/2) (b/2)
  have hA : 0 < A := by unfold A; positivity
  have hD : 0 < D := by unfold D; positivity
  refine ⟨2*A+D,η,by positivity,lt_min (by positivity) (by positivity),?_⟩
  filter_upwards [he,hf,eventually_ge_atTop (1:ℝ)] with N hW hF hn
  have hn' := zero_lt_one.trans_le hn
  have hi := wave_integrable hH h0 ht N
  have hj := h.integrable hd hH h0 ht
  have hw : (∫ p, |wave q N p - G p|) ≤ A*N^(-η) :=
    (h.integral_error hd hH h0 ht hn' hW).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg (min_le_left _ _))) hA.le)
  have hu := (hi.sub hj).abs
  constructor
  · rw [← integral_sub hi hj,← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le hu (.of_forall fun p => (Real.norm_eq_abs _).le)).trans
      (hw.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  have hs := sampled_continuous hd hH h0 ht N
  have ht' := sampled_bound hd hH h0 ht N
  refine (abs_sub_le _ (∫ p, combined (sampled q N) G p) _).trans ?_
  rw [add_mul]
  refine add_le_add ?_ ((response_product_error h hd hH h0 ht hn' hF).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn
      (neg_le_neg (min_le_right _ _))) hD.le))
  rw [← integral_sub (integrable_combined hs ht' hi) (integrable_combined hs ht' hj),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hu.const_mul 2) ?_).trans ?_
  · filter_upwards with p
    rw [combined,combined,← mul_sub,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
      (by linarith [abs_one (α := ℝ),ht' p])) (abs_nonneg _)
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hw (by norm_num)

private lemma fraction_error {x y a b R e : ℝ} (hb : 0 < b)
    (hy : b/2 < y) (hR : a = 2*R*b) (hx : |x-a| ≤ e) (hy' : |y-b| ≤ e) :
    |x/(2*y) - R| ≤ (1+2*|R|)/b*e := by
  have hy₀ : 0 < y := by linarith
  rw [div_mul_eq_mul_div,le_div_iff₀ hb]
  calc
    _ ≤ |x/(2*y) - R| * (2*y) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = |(x/(2*y) - R)*(2*y)| := by rw [abs_mul,abs_of_pos (by positivity : 0 < 2*y)]
    _ = |x-a-(2*R)*(y-b)| := by
      congr 1
      rw [sub_mul,div_mul_cancel₀ _ (by positivity),hR]
      ring
    _ ≤ _ := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),add_mul,one_mul]
      exact add_le_add hx (mul_le_mul_of_nonneg_left hy' (by positivity))

/-- Convergence of the optimal residual fraction to a ratio of two
integrals of the limiting wave, with a power bound in physical time. -/
theorem fraction_rate (h : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    (hG : 0 < ∫ p, G p) {R : ℝ}
    (hR : (∫ p, combined (response G) G p) = 2*R*∫ p, G p) :
    ∃ A η : ℝ, 0 < A ∧ 0 < η ∧ ∀ᶠ t : ℝ in atTop,
      |‖Nt q t - projection d (Nt q t)‖^2 / ‖Nt q t‖^2 - R| ≤ A*t^(-η) := by
  obtain ⟨A,η,hA,hη,he⟩ := paired_error h hd hH h0 ht
  have hc := tendsto_of_power_rate (f := fun N => ∫ p, wave q N p)
    (a := ∫ p, G p) (C := A) hη (he.mono fun _ hu => hu.1)
  have hg := hc.eventually (lt_mem_nhds (half_lt_self hG))
  have ht' := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)
  refine ⟨(1+2*|R|)/(∫ p, G p)*A,η/3,by positivity,by positivity,?_⟩
  filter_upwards [ht'.eventually he,ht'.eventually hg,eventually_gt_atTop (0:ℝ)] with t ht₁ ht₂ hpos
  let N := t^(1/3:ℝ)
  have hn : 0 < N := by unfold N; positivity
  have hb := fraction_error hG ht₂ hR ht₁.2 ht₁.1
  rw [mul_assoc,← scale_rate hpos]
  have eq : ‖Nt q t - projection d (Nt q t)‖^2 / ‖Nt q t‖^2 =
    (∫ p, combined (sampled q N) (wave q N) p) / (2*∫ p, wave q N p) := by
    simpa only [N,scale_cube hpos] using residual_fraction hd hH h0 ht hn
  rw [eq]
  exact hb

end Kpz.Profile.Nonlinear
