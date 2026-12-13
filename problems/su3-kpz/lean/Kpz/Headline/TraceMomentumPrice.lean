import Kpz.Headline.TraceFrequencyControl

/-!
# Integrating the fixed-momentum comparison

The rapidity lattice has a singular momentum weight. A quadratic
bound suffices at the origin, before comparing the two readings on
the finite momentum band. Outside this band the total mass of the
weight controls the error.
-/

noncomputable section

open Real Filter Set MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace Kpz.Headline.Static.Comparison

open Kpz.Transport Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Gauge
open Kpz.Profile.UniformColour.Certificate.Clock
open Correlation

variable {N M A K H k p δ : ℝ} {Y : Type*} [MeasurableSpace Y]

def PhaseBound (κ : Kernel ℝ Y) (N M K : ℝ) (v w : ℝ × Y → ℝ)
    (δ : ℝ := 1/N) : Prop :=
  ∀ᵐ k ∂brillouin, δ/(2*N^2) ≤ |k| → |k| ≤ M/N^2 →
    (∫ y, |v (k,y)-w (k,y)| ∂κ k) ≤ K*N^4*Dk k^2 + (K+1)/N^10

private lemma band_limits (hn : 1 ≤ N) (hm : M ≤ N) (hd : 0 < δ)
    (hp : δ ≤ |p|) (hu : |p| ≤ M) :
    δ/(2*N^2) ≤ |chart N p| ∧ |chart N p| ≤ M/N^2 := by
  have hn' := zero_lt_one.trans_le hn
  have hP : (p/(2*N^2))^2 ≤ 1 := by
    rw [← sq_abs,abs_div,abs_of_pos (by positivity : 0 < 2*N^2)]
    exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr
      (by nlinarith [hu,hm,sq_nonneg (N-1)]))
  constructor
  · apply le_trans _ (Dk_le_abs _)
    apply le_of_sq_le_sq _ (Dk_nonneg _)
    rw [dispersion,le_div_iff₀ (by positivity)]
    apply (mul_le_mul_of_nonneg_left (add_le_add_right hP 1) (by positivity :
      0 ≤ (δ/(2*N^2))^2)).trans
    have ht := pow_le_pow_left₀ (by positivity) hp 2
    rw [sq_abs] at ht
    rw [div_pow]
    field_simp
    linarith [sq_nonneg δ]
  rw [chart,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  refine (mul_le_mul_of_nonneg_left Real.abs_arctan_le_abs
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [abs_div,abs_of_pos (show (0:ℝ)<2*N^2 by positivity)]
  field_simp
  exact hu

private lemma residual (hn : 1 ≤ N) (hp : 1/N ≤ |p|) (hk : 0 ≤ K) :
    (K+1)/N^10 ≤ K*p^2 + (1/N^2)*p^2 := by
  have hn' := zero_lt_one.trans_le hn
  have ht := pow_le_pow_left₀ (by positivity) hp 2
  rw [sq_abs,div_pow,one_pow] at ht
  have hh : 1/N^10 ≤ 1/N^4 := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ hn (by decide))
  rw [add_div,show K/N^10 = K*(1/N^10) by ring]
  refine add_le_add (mul_le_mul_of_nonneg_left (hh.trans ?_) hk) (hh.trans ?_)
  · exact (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ hn (by decide : 2 ≤ 4))).trans ht
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ 1/N^2))

private lemma integrate {g : ℝ → ℝ} (hM : 1 ≤ M) (hm : M ≤ N) (hA : 0 ≤ A)
    (hd : 0 < δ) (hn : 20*A*M*δ ≤ 1) (hH : 0 ≤ H)
    (h : ∀ᵐ p ∂momentumMeasure, |g p| ≤ 4 ∧
      (|p| < δ → |g p| ≤ 20*A*p^2) ∧
      (δ ≤ |p| → |p| ≤ M → |g p| ≤ (2*H+1/N^2)*p^2)) :
    |∫ p, g p ∂momentumMeasure| ≤ 6/M+2*M*H := by
  have hm' := zero_lt_one.trans_le hM
  have hn' := hm'.trans_le hm
  obtain ⟨hu,hu'⟩ := Window.low_cost (show 0 < 2*δ by positivity) 1
  obtain ⟨hv,hv'⟩ := Window.low_cost (show 0 < 2*M by positivity) 1
  obtain ⟨hw,hw'⟩ := Window.high_cost hm'
  let L := (2*H+1/N^2)/2
  have hL : 0 ≤ L := by unfold L; positivity
  refine abs_integral_le_integral_abs.trans
    ((integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
      (((hu.const_mul (10*A)).add (hv.const_mul L)).add hw) ?_).trans ?_)
  · filter_upwards [h] with p hp
    simp only [Pi.add_apply]
    have h₀ : 0 ≤ 10*A*Window.low (2*δ) 1 p := by
      unfold Window.low
      split <;> positivity
    have h₁ : 0 ≤ L*Window.low (2*M) 1 p := by
      unfold Window.low
      split <;> positivity
    by_cases hh : M < |p|
    · rw [Window.high,ite_eq_left hh]
      linarith [hp.1]
    rw [Window.high,ite_eq_right hh,add_zero]
    by_cases hl : |p| < δ
    · apply le_add_of_le_of_nonneg _ h₁
      rw [Window.low,ite_eq_left (show |p| < 2*δ by
        linarith)]
      exact (hp.2.1 hl).trans_eq (by ring)
    apply le_add_of_nonneg_of_le h₀
    rw [Window.low,ite_eq_left (show |p| < 2*M by linarith [le_of_not_gt hh])]
    exact (hp.2.2 (le_of_not_gt hl) (le_of_not_gt hh)).trans_eq (by unfold L; ring)
  rw [integral_add' ((hu.const_mul (10*A)).add (hv.const_mul L)) hw,
    integral_add' (hu.const_mul _) (hv.const_mul _),integral_const_mul,integral_const_mul]
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hu' (by positivity))
    (mul_le_mul_of_nonneg_left hv' hL)) hw').trans
  have h₁ : 20*A*δ ≤ 1/M := by rw [le_div_iff₀ hm']; linarith only [hn]
  have h₂ : M/N^2 ≤ 1/M := by
    rw [div_le_div_iff₀ (by positivity) hm',one_mul,←sq]
    exact pow_le_pow_left₀ hm'.le hm 2
  unfold L
  have he : 0 < 1/M := by positivity
  ring_nf at h₁ h₂ he ⊢
  linarith only [h₁,h₂,mul_nonneg hm'.le hH,he]


def FibreControl (κ : Kernel ℝ Y) (N A P : ℝ) (f : ℝ × Y → ℂ) (v : ℝ × Y → ℝ) : Prop :=
  Measurable f ∧ ∀ᵐ k ∂brillouin,
    Control (κ k) (fun y => f (k,y)) (fun y => v (k,y)) (A*(N^4*Dk k^2)) (P*(N^4*Dk k^2))

variable {κ : Kernel ℝ Y} [IsMarkovKernel κ] {f g r : ℝ × Y → ℂ} {v w z : ℝ × Y → ℝ}
  {P Q R : ℝ}

namespace FibreControl

lemma blank (κ : Kernel ℝ Y) [IsMarkovKernel κ] (N : ℝ) (hA : 0 ≤ A) :
    FibreControl κ N A 0 1 0 := by
  refine ⟨measurable_const,.of_forall fun k => ?_⟩
  exact (Control.blank (κ k)).mono (by positivity) (by simp)

omit [IsMarkovKernel κ] in
lemma widen (hf : FibreControl κ N A P f v) (hA : A ≤ H) :
    FibreControl κ N H P f v := by
  refine ⟨hf.1,?_⟩
  filter_upwards [hf.2] with k h
  exact h.mono (mul_le_mul_of_nonneg_right hA (by positivity)) le_rfl

lemma pair (hf : FibreControl κ N A P f v) (hg : FibreControl κ N A Q g w) :
    FibreControl κ N (4*A) (P+Q) (f*g) (v+w) := by
  refine ⟨hf.1.mul hg.1,?_⟩
  filter_upwards [hf.2,hg.2] with k h h'
  exact (h.both h').mono (le_of_eq (by ring)) (le_of_eq (by ring))

lemma compare (hM : 1 ≤ M) (hm : M ≤ N) (hK : 0 ≤ K)
    (hA : 0 ≤ A) (hd : 1/N ≤ δ) (hn : 20*A*M*δ ≤ 1)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hf : FibreControl κ N (4*A) P f v) (hg : FibreControl κ N (4*A) Q g w)
    (hr : FibreControl κ N A R r z) (hφ : PhaseBound κ N M K v w δ)
    (hi : Integrable (deviation (f*r)) (brillouin ⊗ₘ κ))
    (hj : Integrable (deviation (g*r)) (brillouin ⊗ₘ κ)) :
    |expense κ N (f*r)-expense κ N (g*r)| ≤ 6/M+2*M*(K+P+Q) := by
  have hn₁ := hM.trans hm
  have hn' := zero_lt_one.trans_le hn₁
  obtain ⟨hu,hfu⟩ := pull_cost hn' (hf.1.mul hr.1) hi
  obtain ⟨hv,hgv⟩ := pull_cost hn' (hg.1.mul hr.1) hj
  rw [←hfu,←hgv,total,total,← integral_sub hu hv]
  have hx : Integrable (fun a => loss (pull N (f*r)) a-loss (pull N (g*r)) a)
      (lattice κ N) := hu.sub hv
  rw [Measure.integral_compProd hx]
  have hd' : 0 < δ := lt_of_lt_of_le (by positivity) hd
  apply integrate hM hm hA hd' hn (by positivity)
  filter_upwards [ae_chart hn' hf.2,ae_chart hn' hg.2,ae_chart hn' hr.2,ae_chart hn' hφ]
    with p h h' u φ
  let k := chart N p
  let V (a : ℝ × Y → ℂ) := fun y => a (k,y)
  change let F := |∫ y, loss (V f * V r) y-loss (V g * V r) y ∂κ k|
         F ≤ 4 ∧ (|p| < δ → F ≤ 20*A*p^2) ∧
           (δ ≤ |p| → |p| ≤ M → F ≤ (2*(K+P+Q)+1/N^2)*p^2)
  dsimp only
  rw [integral_sub (h.both u).loss_integrable (h'.both u).loss_integrable]
  have hp : N^4*Dk k^2 ≤ p^2 := (mul_comm _ _).trans_le (dispersion_bound hn' p)
  refine ⟨h.high h' u,fun _ => ?_,fun hl hu => ?_⟩
  · refine (h.low h' u).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hp hA]
  obtain ⟨hl',hu'⟩ := band_limits hn₁ hm hd' hl hu
  apply (h.middle h' u).trans
  apply (add_le_add le_rfl (φ hl' hu')).trans
  linarith only [residual hn₁ (hd.trans hl) hK,mul_le_mul_of_nonneg_left hp hK,
    mul_le_mul_of_nonneg_left hp hP,mul_le_mul_of_nonneg_left hp hQ,
    mul_nonneg hP (sq_nonneg p),mul_nonneg hQ (sq_nonneg p)]

end FibreControl
end Kpz.Headline.Static.Comparison
