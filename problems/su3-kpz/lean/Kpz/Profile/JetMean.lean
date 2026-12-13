import Kpz.Profile.JetDecay

/-!
# Harmonic measure of the two horizontal edges

At the midpoint the density is the same on both horizontal
lines. Their combined mass is one.
-/
noncomputable section

open Real Filter Set MeasureTheory

namespace Kpz.Profile.Cut.Jet
open Complex
open scoped Topology Interval

namespace Strip


variable {f : ℂ → ℂ} {C : ℝ}

def value (f : ℂ → ℂ) (y : ℝ) :=
  ∫ x, (strip x:ℂ) * f (edge x y)

lemma weighted_limit (hf : ∀ z, inside z → AnalyticAt ℂ f z)
    (hg : Growth f C) {y : ℝ} (hy : |y| ≤ 1/2) :
    Tendsto (fun r => ∫ x in -r..r, weighted f y x) atTop
      (𝓝 (value f y - (1/2:ℂ)*f 0)) := by
  have hi : Integrable (weighted f y) :=
    edge_integrable (fun z hz => (hf z hz).sub analyticAt_const) hg.sub hy
  have hc : Integrable (fun x => (strip x:ℂ)) := strip_integrable.ofReal
  have hv : (∫ x, weighted f y x) = value f y - (1/2:ℂ)*f 0 := by
    simp_rw [weighted,mul_sub]
    rw [integral_sub (edge_integrable hf hg hy) (hc.mul_const (f 0)),
      integral_mul_const,integral_complex_ofReal,strip_mass]
    simp [value]
  rw [← hv]
  exact intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id

lemma closed (hf : ∀ z, inside z → AnalyticAt ℂ f z)
    (hg : Growth f C) :
    value f (-1/2) + value f (1/2) = f 0 := by
  have hm := (weighted_limit hf hg (y := -1/2) (by norm_num)).const_mul (2*I)
  have hp := (weighted_limit hf hg (y := 1/2) (by norm_num)).const_mul (-(2*I))
  have hr := (vertical_limit hg (u := fun r => r)
    (tendsto_atTop_mono (fun r => le_abs_self r) tendsto_id)).const_mul I
  have hl := (vertical_limit hg (u := fun r => -r) (l := atTop)
    (tendsto_atTop_mono (fun r => by simpa only [abs_neg,id] using le_abs_self r)
      tendsto_id)).const_mul I
  have ht := ((hm.sub hp).add hr).sub hl
  have h0 : ∀ r : ℝ,
      2*I * (∫ x in -r..r, weighted f (-1/2) x) -
      -(2*I) * (∫ x in -r..r, weighted f (1/2) x) +
      I * verticalIntegral f r - I * verticalIntegral f (-r) = 0 := by
    intro r
    have h := rectangle hf r
    simp_rw [fun x => (horizontal f x).1, fun x => (horizontal f x).2,
      intervalIntegral.integral_const_mul] at h
    exact h
  have he := tendsto_nhds_unique ht
    (tendsto_const_nhds.congr' (.of_forall fun r => (h0 r).symm))
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2:ℂ) ≠ 0) I_ne_zero)
  linear_combination he

theorem mean (hf : ∀ z, inside z → AnalyticAt ℂ f z)
    (hg : Growth f C) :
    (∫ x, (strip x:ℂ)*(f (edge x (-1/2))+f (edge x (1/2)))) = f 0 := by
  simp_rw [mul_add]
  rw [integral_add (edge_integrable hf hg (y := -1/2) (by norm_num))
    (edge_integrable hf hg (y := 1/2) (by norm_num))]
  exact closed hf hg

end Strip
end Kpz.Profile.Cut.Jet
