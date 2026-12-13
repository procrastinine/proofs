module

public import Quench.Potts.Analytic.HalfPlanePick

/-!
# The sharp speed from two endpoint readings

For a holomorphic contraction on the unit strip we bound the distance
between its two endpoint phases by the inward normal derivative at zero.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Pick

open Complex Set
open scoped ComplexConjugate Real

variable {f : ℂ → ℂ} {d : ℝ}

theorem slope (h₀ : f (-I) = 1) (hd : HasDerivAt f (-(d:ℂ)) (-I)) :
    Tendsto (fun t : ℝ => (1-‖f (-I+t)‖^2)/t) (𝓝[>] 0) (𝓝 (2*d)) := by
  have he : HasDerivAt (fun z : ℂ => f (-I+z)) (-(d:ℂ)) ((0:ℝ):ℂ) := by
    have hp : HasDerivAt f (-(d:ℂ)) (-I+0) := by simpa
    simpa [Function.comp_def] using! hp.comp (0:ℂ) ((hasDerivAt_id' (0:ℂ)).const_add (-I))
  have hs := he.comp_ofReal.norm_sq.const_sub 1
  have hl := hs.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE (0:ℝ))
  simp only [ofReal_zero, add_zero, h₀, norm_one, one_pow, zero_add, sub_self, sub_zero,
    Complex.inner, map_one, mul_one, Complex.neg_re, Complex.ofReal_re,
    smul_eq_mul, mul_neg, neg_neg] at hl
  simpa only [div_eq_inv_mul] using hl

theorem half_speed (hd : DifferentiableOn ℂ f right) (hf : ∀ z ∈ right, ‖f z‖ ≤ 1)
    (h₀ : f (-I) = 1) (he : HasDerivAt f (-(d:ℂ)) (-I)) (hc : ContinuousAt f I)
    (hs : ∀ a ∈ right, ‖f (conj a)‖ = ‖f a‖) :
    ‖1 - f I‖ ≤ 2*d := by
  let a (t : ℝ) := -I + (t:ℂ)
  have h : Tendsto a (𝓝[>] 0) (𝓝 (-I)) := by
    have h : Continuous a := by unfold a; fun_prop
    simpa [a] using h.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  have h' : Tendsto (fun t => conj (a t)) (𝓝[>] 0) (𝓝 I) := by
    simpa only [Complex.star_def, map_neg, Complex.conj_I, neg_neg] using h.star
  have L := (tendsto_const_nhds (x := (1:ℂ)) (f := 𝓝[>] (0:ℝ))).sub
    ((he.continuousAt.tendsto.comp h |>.star).mul (hc.tendsto.comp h'))
  have R := h.norm.mul (slope h₀ he)
  have hu : ‖1 - star (f (-I)) * f I‖ ≤ ‖-I‖ * (2*d) := by
    refine le_of_tendsto_of_tendsto L.norm R ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hm : a t ∈ right := by simpa [a, right] using ht
    have hb := symmetric hd hf hm (hs _ hm)
    rw [show (a t).re = t by simp [a], mul_comm t, ← le_div_iff₀ ht, mul_div_assoc] at hb
    exact hb
  simpa [h₀] using hu


def strip : Set ℂ := {s | 0 < s.re ∧ s.re < 1}

/-- Inverse of the exponential coordinate on the strip. -/
def chart (w : ℂ) : ℂ := 1/2 + log w / (I*(π:ℂ))

theorem chart_maps : MapsTo chart right strip := by
  intro w hw
  have h := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw))
  have e : (chart w).re = 1/2 + arg w / π := by
    unfold chart
    simp only [Complex.add_re, Complex.div_re]
    simp [Complex.normSq_apply]
    have hp := Real.pi_pos
    field_simp
    exact Complex.log_im _
  change 0 < _ ∧ _ < 1
  rw [e]
  constructor
  · rw [add_comm, ← neg_lt_iff_pos_add, lt_div_iff₀ Real.pi_pos]
    linarith
  · rw [add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ Real.pi_pos]
    linarith

theorem chart_diff {z : ℂ} (h : z ∈ slitPlane) :
    HasDerivAt chart (z⁻¹/(I*(π:ℂ))) z :=
  ((Complex.hasDerivAt_log h).div_const _).const_add _

@[simp] theorem chart_zero : chart (-I) = 0 := by
  rw [chart, log_neg_I]
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

@[simp] theorem chart_one : chart I = 1 := by
  rw [chart, log_I]
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

theorem chart_conj {w : ℂ} (h : w ∈ right) : chart (conj w) = 1 - conj (chart w) := by
  rw [chart, chart, Complex.log_conj_eq_ite]
  have he : w.arg ≠ π := by
    have hh := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h))
    linarith [Real.pi_pos]
  simp [he, map_ofNat]
  ring

/-- Distance of the endpoint phases. The derivative is in the strip
coordinate, before taking the exponential map. -/
theorem strip_speed (hd : DifferentiableOn ℂ f strip) (hf : ∀ z ∈ strip, ‖f z‖ ≤ 1)
    (h₀ : f 0 = 1) (he : HasDerivAt f (-(d:ℂ)) 0) (hc : ContinuousAt f 1)
    (hs : ∀ z ∈ strip, ‖f (1 - conj z)‖ = ‖f z‖) :
    π * ‖1 - f 1‖ ≤ 2*d := by
  have hm : DifferentiableOn ℂ chart right :=
    fun _ h => (chart_diff (Or.inl h)).differentiableAt.differentiableWithinAt
  have h₁ : HasDerivAt (f ∘ chart) (-(↑(d/π) : ℂ)) (-I) := by
    have he' : HasDerivAt f (-(d:ℂ)) (chart (-I)) := by simpa
    have h := he'.comp (-I) (chart_diff (by simp [slitPlane]))
    convert h using 1
    push_cast
    field_simp
    rw [I_sq]
    ring
  have h₂ : ContinuousAt (f ∘ chart) I := by
    have hc' : ContinuousAt f (chart I) := by simpa
    exact hc'.comp (chart_diff (by simp [slitPlane])).continuousAt
  have h := half_speed (hd.comp hm chart_maps) (fun _ h => hf _ (chart_maps h))
    (by simp [h₀]) h₁ h₂ (fun w hw => by simpa [chart_conj hw] using hs _ (chart_maps hw))
  rw [Function.comp_apply, chart_one, ← mul_div_assoc,
    le_div_iff₀ Real.pi_pos, mul_comm] at h
  exact h

/-- Control from the derivative at the lower endpoint of the half-plane. -/
theorem julia (hd : DifferentiableOn ℂ f right) (hf : ∀ z ∈ right, ‖f z‖ ≤ 1)
    (h₀ : f (-I) = 1) (he : HasDerivAt f (-(d:ℂ)) (-I)) {b : ℂ} (hb : b ∈ right) :
    4*b.re * ‖1 - f b‖^2 ≤ ‖b+I‖^2 * (2*d*(1-‖f b‖^2)) := by
  let a (t : ℝ) := -I + (t:ℂ)
  have h : Tendsto a (𝓝[>] 0) (𝓝 (-I)) := by
    have h : Continuous a := by unfold a; fun_prop
    simpa [a] using h.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  have hc : Tendsto (fun t => conj (f (a t))) (𝓝[>] 0) (𝓝 1) := by
    simpa only [Complex.star_def, h₀, map_one, Function.comp_def] using
      (he.continuousAt.tendsto.comp h).star
  have ha : Tendsto (fun t => conj (a t)) (𝓝[>] 0) (𝓝 I) := by
    simpa only [Complex.star_def, map_neg, Complex.conj_I, neg_neg] using h.star
  have L := ((tendsto_const_nhds (x := (1:ℂ)) (f := 𝓝[>] (0:ℝ))).sub
    (hc.mul_const (f b))).norm.pow 2 |>.const_mul (4*b.re)
  have R := ((ha.const_add b).norm.pow 2).mul ((slope h₀ he).mul_const (1-‖f b‖^2))
  rw [one_mul] at L
  refine le_of_tendsto_of_tendsto L R ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hm : a t ∈ right := by simpa [a, right] using ht
  have hp := pick hd hf hm hb
  rw [show (a t).re = t by simp [a]] at hp
  field_simp
  convert hp using 1 <;> ring
end Quench.Potts.Pick
end
