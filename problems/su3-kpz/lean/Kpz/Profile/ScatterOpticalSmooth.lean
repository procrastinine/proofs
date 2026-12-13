import Kpz.Profile.ScatterOpticalHeat

/-!
# The asymptotic smoothed current at zero momentum

Short times give an integrable improvement of the uniform transform
error. The Gaussian integral then transfers its power remainder to
the smooth frequency weight in the row bound.
-/

noncomputable section
open Matrix Real MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Kpz.Profile
open Kpz.Fibre Kpz.Rows Kpz.Setting Kpz.Transport Kpz.ZeroMomentum

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {G : ℝ → ℝ}

namespace Optical

def normalizer : ℝ := 2^(4/3:ℝ) * Real.Gamma (7/6) * Real.Gamma (1/6) / (2*Real.pi)

lemma normalizer_pos : 0 < normalizer := by unfold normalizer; positivity

lemma heat_normalization (x : ℝ) :
    4*√Real.pi * (normalizer*x) = 2*x*Heat.coefficient (4/3) := by
  rw [normalizer,Heat.coefficient,show (4/3:ℝ)/2-1/2=1/6 by norm_num,
    show ((4/3:ℝ)+1)/2 = 7/6 by norm_num]
  have hh := Real.sq_sqrt Real.pi_pos.le
  field_simp
  rw [hh]
  ring

private lemma smooth_scale {v : ℝ} (hv : 0 < v) (ω : ℝ) :
    smoothInv 1 (ω/v) = v*smoothInv v ω := by
  have he : (1:ℝ)^2+(ω/v)^2 = (v^2+ω^2)/v^2 := by field_simp
  rw [smoothInv,smoothInv,he,Real.sqrt_div (by positivity),Real.sqrt_sq hv.le]
  field_simp

lemma scaled_smooth {v : ℝ} (hv : 0 < v) (μ : Measure ℝ) :
    (∫ x, smoothInv 1 x ∂rescaled μ v) = v^(1/3:ℝ)*smoothCurrent μ v := by
  rw [rescaled_integral hv _ (smooth_continuous zero_lt_one).measurable,smoothCurrent]
  simp_rw [smooth_scale hv,integral_const_mul]
  rw [←mul_assoc,←Real.rpow_add_one hv.ne',show (-2/3:ℝ)+1=1/3 by norm_num]

private lemma interpolate {t v δ B C X : ℝ} (hv : 0 < v)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hb : 0 < B) (hc : 0 < C)
    (hx : X ≤ C*v^δ*|t|^((4/3:ℝ)-δ))
    (hs : |t| ≤ v → X ≤ B*|t|^(4/3:ℝ)) :
    X ≤ (B+C)*v^(δ/2)*|t|^((4/3:ℝ)-δ/2) := by
  rcases le_total |t| v with ht|ht
  · refine (hs ht).trans ?_
    have he : |t|^(4/3:ℝ) = |t|^(δ/2)*|t|^((4/3:ℝ)-δ/2) := by
      rw [←Real.rpow_add_of_nonneg (abs_nonneg _) (by positivity) (by linarith)]
      congr 1
      ring
    rw [he,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (le_add_of_nonneg_right hc.le) (Real.rpow_le_rpow (abs_nonneg _) ht (by positivity))
      (by positivity) (by positivity)) (by positivity)
  refine hx.trans ?_
  have h₁ : v^δ = v^(δ/2)*v^(δ/2) := by rw [←Real.rpow_add hv,add_halves]
  have h₂ : |t|^((4/3:ℝ)-δ/2) = |t|^(δ/2)*|t|^((4/3:ℝ)-δ) := by
    rw [←Real.rpow_add (hv.trans_le ht)]
    congr 1
    ring
  rw [h₁,h₂,←mul_assoc C,mul_assoc (C*v^(δ/2))]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hb.le) (by positivity))
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hv.le ht (by positivity)) (by positivity))
    (by positivity) (by positivity)

private lemma short_time (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    {v t : ℝ} (hv : 0 < v) (hs : |t| ≤ v) :
    (∫ y, kernT t y ∂rescaled (Ik q 0) v) ≤ 2*|t|^(4/3:ℝ) := by
  by_cases he : t = 0
  · rw [he,zero_kernel]
    positivity
  rw [scaled_wave q hv (by simp [Real.pi_pos.le]) he]
  have hp := abs_pos.mpr he
  have hn : (|t|/v)^(1/3:ℝ) ≤ 1 :=
    Real.rpow_le_one (by positivity) ((div_le_one hv).mpr hs) (by norm_num)
  exact mul_le_of_le_one_right (by positivity)
    ((wave_le_square hH h0 ht (by positivity) _).trans (pow_le_one₀ (by positivity) hn))

lemma smooth_error {v A c C : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] (hv : 0 < v)
    (hc : c < 1/3)
    (he : ∀ t, |(∫ x, kernT t x ∂rescaled μ v) - 2*A*|t|^(4/3:ℝ)| ≤
      C*v^c*|t|^((4/3:ℝ)-c)) :
    |v^(1/3:ℝ)*smoothCurrent μ v - normalizer*A| ≤
      C*Heat.coefficient ((4/3:ℝ)-c)/(4*√Real.pi)*v^c := by
  have hp : 1 < (4/3:ℝ)-c := by linarith
  have hl := Heat.weighted_integrable (rescaled μ v)
  have hr := (Heat.integrable (by norm_num : (1:ℝ)<4/3)).const_mul (2*A)
  have hb := (Heat.integrable hp).const_mul (C*v^c)
  have hd : ∀ᵐ p ∂Heat.measure, 0 < p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  have hi : |(∫ p, Heat.weight p*(∫ y, kernT (Heat.time p) y ∂rescaled μ v) ∂Heat.measure) -
      ∫ p, 2*A*(Heat.weight p*|Heat.time p|^(4/3:ℝ)) ∂Heat.measure| ≤
      C*v^c*Heat.coefficient ((4/3:ℝ)-c) := by
    rw [←integral_sub hl hr,←Real.norm_eq_abs,←Heat.moment hp,←integral_const_mul]
    apply norm_integral_le_of_norm_le hb
    filter_upwards [hd] with p hp'
    have hw : 0 ≤ Heat.weight p := laplace_nonneg hp'.le
    rw [Real.norm_eq_abs,mul_left_comm (2*A),←mul_sub,abs_mul,abs_of_nonneg hw,
      mul_left_comm (C*v^c)]
    exact mul_le_mul_of_nonneg_left (he _) hw
  rw [Heat.representation,scaled_smooth hv,integral_const_mul,
    Heat.moment (by norm_num : (1:ℝ)<4/3),←heat_normalization] at hi
  have hs : 0 < 4*√Real.pi := by positivity
  rw [←mul_sub,abs_mul,abs_of_pos hs] at hi
  apply le_of_mul_le_mul_left _ hs
  exact hi.trans_eq (by field_simp)

end Optical

open Optical

theorem StrongLimit.smooth_rate (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ v : ℝ, 0 < v →
      |v^(1/3:ℝ)*smoothCurrent (Ik q 0) v - normalizer*G 0| ≤ C*v^c := by
  obtain ⟨δ,B,hδ,hδ',hB,hb⟩ := h.optical_transform hd hH h0 ht
  have hg := h.zero_pos hd hH h0 ht
  let D := 2+2*G 0
  have hD : 0 < D := by unfold D; positivity
  have hp := Heat.coefficient_pos (by linarith : 1 < (4/3:ℝ)-δ/2)
  refine ⟨δ/2,(D+B)*Heat.coefficient ((4/3:ℝ)-δ/2)/(4*√Real.pi),by positivity,
    by positivity,fun v hv => smooth_error hv (by linarith) (fun t => ?_)⟩
  have he := hb 0 v hv (by simp [Real.pi_pos.le]) t
  rw [zero_div,zero_mul,mul_right_comm (2:ℝ) _ (G 0)] at he
  refine interpolate hv hδ hδ' hD hB he (fun hs => ?_)
  have hl : 0 ≤ ∫ y, kernT t y ∂rescaled (Ik q 0) v := integral_nonneg (kernT_nonneg t)
  have hu := short_time hH h0 ht hv hs
  have hp' : 0 ≤ |t|^(4/3:ℝ) := by positivity
  unfold D
  rw [abs_le]
  constructor <;> linarith [mul_nonneg hg.le hp']

end Kpz.Profile
