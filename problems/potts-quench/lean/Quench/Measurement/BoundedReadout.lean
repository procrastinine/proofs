module

public import Quench.Measurement.TraceTest

/-!
# Measurements with small signals and exponentially small errors

A common eigenbasis describes a single real-valued measurement on the
two preparations. Imaginary arguments of its generating function detect
a small change of the mean. Real arguments control both tails for
the decision threshold at the midpoint.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Discrimination


open Protocol
open scoped InnerProductSpace

variable {J K H : Type*} [Fintype J] [Fintype K] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (ρ σ : State J H) (e : OrthonormalBasis K ℂ H)
  (v : K → ℝ)

def characteristic (t : ℝ) :=
  ∑ i, (ρ.diagonal (e i) : ℂ) * Complex.exp ((t*v i : ℝ) * Complex.I)

def centered (a t : ℝ) :=
  ∑ i, ρ.diagonal (e i) * Real.exp (t * (v i - a))

theorem characteristic_le (t : ℝ) :
    ‖characteristic ρ e v t - characteristic σ e v t‖ ≤ 2 * distance ρ σ := by
  rw [characteristic, characteristic, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  simp only [← sub_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  linarith [diagonal_distance ρ σ e]

/-- A local lower bound for the complex exponential. -/
theorem log_difference {z w : ℂ} (h : ‖z-w‖ ≤ 1/2) :
    Real.exp w.re * (‖z-w‖/2) ≤ ‖Complex.exp z - Complex.exp w‖ := by
  have he : Complex.exp z - Complex.exp w =
      Complex.exp w * (Complex.exp (z-w) - 1) := by
    rw [mul_sub, ← Complex.exp_add, add_sub_cancel, mul_one]
  rw [he, norm_mul, Complex.norm_exp]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hu := Complex.norm_exp_sub_one_sub_id_le (x := z-w) (by linarith)
  have ha := norm_sub_norm_le (z-w) (Complex.exp (z-w)-1)
  rw [norm_sub_rev (z-w) (Complex.exp (z-w)-1)] at ha
  nlinarith [norm_nonneg (z-w)]

variable {ρ σ e v}

/-- Only the difference of the logarithms has to be controlled to relative
precision. The common phase may be arbitrarily large. -/
theorem small_signal {z w : ℂ} {t D b c : ℝ}
    (hρ : characteristic ρ e v t = Complex.exp z)
    (hσ : characteristic σ e v t = Complex.exp w)
    (h0 : 0 ≤ b) (hb : b ≤ Real.exp w.re) (h1 : c * D ≤ ‖z-w‖)
    (h2 : ‖z-w‖ ≤ 1/2) :
    b*c/4 * D ≤ distance ρ σ := by
  have ht := characteristic_le ρ σ e v t
  rw [hρ, hσ] at ht
  have hu := (log_difference h2).trans ht
  linarith [mul_le_mul_of_nonneg_left h1 h0,
    mul_le_mul_of_nonneg_right hb (norm_nonneg (z-w))]

private theorem cutoff_bound (ρ : State J H) (e : OrthonormalBasis K ℂ H) (v : K → ℝ)
    (s : Finset K) (a t d : ℝ) (h : ∀ i ∈ s, d ≤ t * (v i - a)) :
    ∑ i ∈ s, ρ.diagonal (e i) ≤ Real.exp (-d) * centered ρ e v a t := by
  unfold centered
  rw [mul_sum]
  refine (sum_le_sum (s := s) fun i hi => ?_).trans (sum_le_sum_of_subset_of_nonneg
    (subset_univ s) fun i _ _ => mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (ρ.diagonal_nonneg _) (Real.exp_pos _).le))
  rw [mul_left_comm, ← Real.exp_add]
  exact le_mul_of_one_le_right (ρ.diagonal_nonneg _) (Real.one_le_exp_iff.mpr
    (by linarith [h i hi]))

/-- Testing the upper half-line of a single measurement. -/
theorem midpoint_error {a b t d : ℝ} (ht : 0 ≤ t) (hd : 2*d ≤ t * (a-b)) :
    1 - distance ρ σ ≤ Real.exp (-d) * centered ρ e v a (-t) +
      Real.exp (-d) * centered σ e v b t := by
  classical
  let s := univ.filter fun i => (a+b)/2 ≤ v i
  have h1 := cutoff_bound ρ e v sᶜ a (-t) d (by
    intro i hi
    have hc : v i < (a+b)/2 := by simpa [s] using hi
    nlinarith [mul_le_mul_of_nonneg_left hc.le ht])
  have h2 := cutoff_bound σ e v s b t d (by
    intro i hi
    have hc : (a+b)/2 ≤ v i := (mem_filter.mp hi).2
    nlinarith [mul_le_mul_of_nonneg_left hc ht])
  have hh := (event_test e s).lower ρ σ
  rw [event_value, event_value] at hh
  have he := s.sum_add_sum_compl (fun i => ρ.diagonal (e i))
  rw [outcome_sum] at he
  linarith


/-- A measurement with uniform control of both real and imaginary values of
the logarithmic moment generating function. -/
structure Readout (ρ σ : State J H) (e : OrthonormalBasis K ℂ H)
    (v : K → ℝ) (a b c C R D : ℝ) : Prop where
  signal : c*D ≤ a-b
  speed : a-b ≤ C*D
  positive : ∀ t : ℝ, 0 ≤ t → t ≤ R*D → centered σ e v b t ≤ Real.exp (C*t^2)
  negative : ∀ t : ℝ, 0 ≤ t → t ≤ R*D → centered ρ e v a (-t) ≤ Real.exp (C*t^2)
  frequency : ∀ t : ℝ, 0 ≤ t → t ≤ R → ∃ z w : ℂ,
    characteristic ρ e v t = Complex.exp z ∧ characteristic σ e v t = Complex.exp w ∧
    -(C*t^2) ≤ w.re ∧ ‖z-w - ((t*(a-b):ℝ):ℂ)*Complex.I‖ ≤ C*t^2*D

variable {a b c C R D : ℝ}

theorem Readout.exponential (h : Readout ρ σ e v a b c C R D)
    (hD : 0 ≤ D) {s : ℝ} (hs : 0 ≤ s) (hr : s ≤ R) (hsmall : 4*C*s ≤ c) :
    1 - distance ρ σ ≤ 2 * Real.exp (-(s*c/4)*D^2) := by
  have ht := mul_nonneg hs hD
  have hr' := mul_le_mul_of_nonneg_right hr hD
  have hh := midpoint_error (e := e) (v := v) (ρ := ρ) (σ := σ) (a := a) (b := b)
    (d := s*c/2*D^2) ht (by nlinarith only [mul_le_mul_of_nonneg_left h.signal ht])
  have hx := (h.negative _ ht hr').trans le_rfl
  have hy := h.positive _ ht hr'
  have hu : Real.exp (-(s*c/2*D^2)) * Real.exp (C*(s*D)^2) ≤
      Real.exp (-(s*c/4)*D^2) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_right hsmall
      (mul_nonneg hs (sq_nonneg D))]
  rw [two_mul]
  exact hh.trans (add_le_add
    ((mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le).trans hu)
    ((mul_le_mul_of_nonneg_left hy (Real.exp_pos _).le).trans hu))

theorem Readout.linear (h : Readout ρ σ e v a b c C R D)
    (hD : 0 ≤ D) (hc : 0 < c) (hC : 0 ≤ C)
    {t : ℝ} (ht : 0 ≤ t) (hr : t ≤ R) (ht1 : t ≤ 1)
    (hsmall : 2*C*t ≤ c) (hmax : 4*t*C*D ≤ 1) :
    Real.exp (-C) * (t*c/2) / 4 * D ≤ distance ρ σ := by
  obtain ⟨z,w,hz,hw,hw',hzw⟩ := h.frequency t ht hr
  have hp := h.signal
  have hab : 0 ≤ a-b := (mul_nonneg hc.le hD).trans hp
  let u : ℂ := ((t*(a-b):ℝ) : ℂ) * Complex.I
  have hu : ‖u‖ = t * (a-b) := by
    rw [show u = _ from rfl, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_of_nonneg (mul_nonneg ht hab)]
  refine small_signal hz hw (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_) ?_ ?_
  · nlinarith [mul_le_mul_of_nonneg_left (pow_le_one₀ ht ht1 (n := 2)) hC]
  · have hh := norm_sub_norm_le u (z-w)
    rw [norm_sub_rev u, hu] at hh
    change ‖z-w-u‖ ≤ _ at hzw
    nlinarith only [hh, hzw, mul_le_mul_of_nonneg_left hp ht,
      mul_le_mul_of_nonneg_right hsmall (mul_nonneg ht hD)]
  · have hh := norm_sub_norm_le (z-w) u
    rw [hu] at hh
    change ‖z-w-u‖ ≤ _ at hzw
    nlinarith only [hh, hzw, mul_le_mul_of_nonneg_left h.speed ht, hmax,
      mul_le_mul_of_nonneg_right ht1 (mul_nonneg (mul_nonneg hC ht) hD)]

end Quench.Discrimination
end
