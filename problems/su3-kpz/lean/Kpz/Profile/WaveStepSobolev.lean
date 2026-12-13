import Kpz.Profile.WaveStepSegment
import Kpz.Profile.WaveFrequencyPower

/-!
# Weighted square estimates for a step

For a first-order zero at the origin and inverse linear decay at
infinity, every Fourier weight of order below one half is integrable
against the squared amplitude. Keeping the transition scale explicit
gives the rate in the Sobolev norm.
-/

noncomputable section

open Real MeasureTheory Set Filter
open scoped Topology ENNReal

namespace Kpz.Profile.Step

open Kpz.Transport

variable {s B L : ℝ}

lemma even_integrable {f : ℝ → ℝ} (hi : IntegrableOn f (Ioi 0)) :
    Integrable fun x => f |x| := by
  have h := hi.integrable_indicator measurableSet_Ioi
  refine (h.add h.comp_neg).congr ?_
  filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff]] with x hx
  rcases lt_or_gt_of_ne hx with hx|hx
  · simp [hx.not_gt,neg_pos.mpr hx,abs_of_neg hx]
  simp [hx,hx.not_gt,abs_of_pos hx]

private def majorant (B L t : ℝ) : ℝ := min (B^2/L^4*t^4) (B^2)

private lemma majorant_growth (hL : 0 < L) (B t : ℝ) :
    |majorant B L t| ≤ B^2 * L^(-4:ℝ) * t^(4:ℝ) := by
  have hn : 0 ≤ majorant B L t := le_min (by positivity) (sq_nonneg _)
  have h4 (x : ℝ) : x^(4:ℝ) = x^4 := by norm_cast
  rw [abs_of_nonneg hn,Real.rpow_neg hL.le,h4 L,h4 t,← div_eq_mul_inv]
  exact min_le_left _ _

private lemma majorant_half (hL : 0 < L) (B : ℝ) {p : ℝ} (hp : 0 < p) (hp' : p < 4) :
    IntegrableOn (fun x => majorant B L x * weight p x) (Ioi 0) ∧
    |∫ x in Ioi (0:ℝ), majorant B L x * weight p x| ≤
      (B^2/(4-p) + B^2/p) * L^(-p) := by
  have hm : Measurable (majorant B L) := by unfold majorant; fun_prop
  have hn (t : ℝ) : 0 ≤ majorant B L t := le_min (by positivity) (sq_nonneg _)
  have ha (x : ℝ) (_ : 0 < x) : |majorant B L x| ≤ B^2 :=
    (abs_of_nonneg (hn x)).le.trans (min_le_right _ _)
  have he := Frequency.weighted_rate (A := B^2) (B := B^2) (h := L^(-4:ℝ))
    (a := 4) hm (by positivity) hp hp' (fun x _ => majorant_growth hL B x) ha
  rw [← Real.rpow_mul hL.le,show -4*(p/4) = -p by ring] at he
  exact he

private lemma even_bound {f : ℝ → ℝ} {C D : ℝ} (hi : IntegrableOn f (Ioi 0))
    (he : |∫ x in Ioi (0:ℝ), f x| ≤ C * D) :
    Integrable (fun x => f |x|) ∧ (∫ x, f |x|) ≤ 2 * C * D := by
  refine ⟨even_integrable hi,?_⟩
  rw [integral_comp_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans he) (by norm_num)

private lemma majorant_bound (hL : 0 < L) (B : ℝ) {p : ℝ} (hp : 0 < p) (hp' : p < 4) :
    Integrable (fun x => majorant B L |x| * weight p |x|) ∧
    (∫ x, majorant B L |x| * weight p |x|) ≤
      2 * (B^2/(4-p) + B^2/p) * L^(-p) := by
  obtain ⟨hi,he⟩ := majorant_half hL B hp hp'
  exact even_bound (f := fun x => majorant B L x * weight p x)
    (C := B^2/(4-p) + B^2/p) (D := L^(-p)) hi he

private lemma power_bound (hL : 0 < L) (hs : 0 ≤ s) (hs' : s < 1/2) (u : Signal)
    (hb : ∀ᵐ x, ‖u x‖ ≤ B*|x|/L^2 ∧ |x| * ‖u x‖ ≤ B) :
    Integrable (fun x => ‖u x‖^2 * |x|^(2*s)) ∧
    (∫ x, ‖u x‖^2 * |x|^(2*s)) ≤
      2 * (B^2/(4-(1-2*s)) + B^2/(1-2*s)) * L^(-(1-2*s)) := by
  obtain ⟨hi,he⟩ := majorant_bound hL B (by linarith : 0 < 1-2*s) (by linarith)
  have hl : ∀ᵐ x, ‖u x‖^2 * |x|^(2*s) ≤ majorant B L |x| * weight (1-2*s) |x| := by
    filter_upwards [hb,show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff]] with x hx h₀
    have hp := abs_pos.mpr h₀
    have h : (|x| * ‖u x‖)^2 ≤ majorant B L |x| := by
      refine le_min ?_ (pow_le_pow_left₀ (by positivity) hx.2 2)
      refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hx.1 hp.le) 2).trans_eq ?_
      ring
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h (weight_nonneg _ _))
    rw [weight,abs_abs,show -1-(1-2*s) = 2*s + -2 by ring,Real.rpow_add hp,
      Real.rpow_neg hp.le,Real.rpow_two,mul_pow]
    field_simp
    exact le_rfl
  have hm : AEStronglyMeasurable (fun x => ‖u x‖^2 * |x|^(2*s)) volume := by
    have h := (Lp.memLp u).aestronglyMeasurable
    fun_prop
  have hi' := hi.mono' hm (hl.mono fun x hx => (Real.norm_of_nonneg (by positivity :
    0 ≤ ‖u x‖^2 * |x|^(2*s))).le.trans hx)
  exact ⟨hi',(integral_mono_ae hi' hi hl).trans he⟩

def sobolevEnergy (u : Signal) (s ξ : ℝ) : ℝ :=
  ‖u ξ‖^2 * (1+(angular ξ)^2)^s

def sobolevFactor (B s : ℝ) : ℝ :=
  2*(B^2/(4-1:ℝ) + B^2/(1:ℝ)) + (2*π)^(2*s) *
    (2*(B^2/(4-(1-2*s)) + B^2/(1-2*s)))

lemma sobolevFactor_pos (hB : 0 < B) (hs₀ : 0 ≤ s) (hs : s < 1/2) : 0 < sobolevFactor B s := by
  have : 0 < 1-2*s := by linarith
  have ha : 0 < 4-(1-2*s) := by linarith
  unfold sobolevFactor
  positivity

theorem sobolev_bound (hL : 1 ≤ L) (hs : 0 ≤ s) (hs' : s < 1/2) (u : Signal)
    (hb : ∀ᵐ x, ‖u x‖ ≤ B*|x|/L^2 ∧ |x| * ‖u x‖ ≤ B) :
    Integrable (sobolevEnergy u s) ∧
    (∫ x, sobolevEnergy u s x) ≤ sobolevFactor B s * L^(-(1-2*s)) := by
  have hL' := zero_lt_one.trans_le hL
  obtain ⟨hi,he⟩ := power_bound hL' hs hs' u hb
  have h₀ := (power_bound hL' le_rfl (by norm_num : (0:ℝ)<1/2) u hb).2
  simp only [mul_zero,sub_zero,Real.rpow_zero,mul_one] at h₀
  let D : ℝ := (2*π)^(2*s)
  have hD : 0 < D := by unfold D; positivity
  let f (x : ℝ) := ‖u x‖^2 + D * (‖u x‖^2 * |x|^(2*s))
  have hf : Integrable f := (square_integrable u).add (hi.const_mul D)
  have hle (x : ℝ) : sobolevEnergy u s x ≤ f x := by
    unfold sobolevEnergy
    refine (mul_le_mul_of_nonneg_left (Real.rpow_add_le_add_rpow
      zero_le_one (sq_nonneg _) hs (by linarith)) (sq_nonneg _)).trans_eq ?_
    rw [Real.one_rpow,← sq_abs (angular x),angular,abs_mul,abs_of_pos (by positivity :
      (0:ℝ) < 2*π),← Real.rpow_two (2*π*|x|),← Real.rpow_mul (by positivity),Real.mul_rpow
      (by positivity) (by positivity)]
    unfold f D
    ring
  have hm : AEStronglyMeasurable (sobolevEnergy u s) volume := by
    have hu := (Lp.memLp u).aestronglyMeasurable
    unfold sobolevEnergy angular
    fun_prop
  have hu := hf.mono' hm (.of_forall fun x => (Real.norm_of_nonneg (by
    unfold sobolevEnergy; positivity : 0 ≤ sobolevEnergy u s x)).le.trans (hle x))
  refine ⟨hu,(integral_mono hu hf hle).trans ?_⟩
  unfold f
  rw [integral_add (square_integrable u) (hi.const_mul D),integral_const_mul,sobolevFactor,
    add_mul,mul_assoc ((2*π)^(2*s))]
  refine add_le_add (h₀.trans ?_) (mul_le_mul_of_nonneg_left he hD.le)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) (by norm_num; positivity)

end Kpz.Profile.Step
