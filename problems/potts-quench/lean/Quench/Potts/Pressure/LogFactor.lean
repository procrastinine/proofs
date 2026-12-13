module

public import Quench.Potts.BandContraction
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# The logarithmic factors of the extensive normalization

In the variable w = z(1-z), each factor is linear and remains in
the right half-plane on a common open neighbourhood. Adjacent
logarithms are compared before summing over the zeros of the sine.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Factor

open Real Set

def region : Set ℂ := {w | -1 < w.re}

theorem region_open : IsOpen region :=
  isOpen_lt continuous_const Complex.continuous_re

def coeff (d : ℝ) := 1 / (d*(d+1))

def linear (d : ℝ) (w : ℂ) := 1+(coeff d:ℂ)*w

def term (d : ℝ) (w : ℂ) := Complex.log (linear d w)

variable {a d : ℝ} {w : ℂ}

theorem coeff_pos (hd : 1 ≤ d) : 0 < coeff d := by
  have : 0 < d := by linarith
  unfold coeff
  positivity

theorem coeff_le (ha : 1 ≤ a) (hd : a ≤ d) : coeff d ≤ coeff a := by
  have h : 0 < a := by linarith
  have h' : 0 < d := h.trans_le hd
  unfold coeff
  gcongr

theorem coeff_half (hd : 1 ≤ d) : coeff d ≤ 1/2 := by
  exact (coeff_le (le_refl 1) hd).trans (by norm_num [coeff])

theorem linear_re (hd : 1 ≤ d) (hw : w ∈ region) : 1/2 ≤ (linear d w).re := by
  change -1 < w.re at hw
  simp [linear]
  nlinarith [coeff_pos hd, coeff_half hd]

theorem linear_slit (hd : 1 ≤ d) (hw : w ∈ region) : linear d w ∈ Complex.slitPlane :=
  Or.inl (by linarith [linear_re hd hw])

theorem linear_ne (hd : 1 ≤ d) (hw : w ∈ region) : linear d w ≠ 0 :=
  Complex.slitPlane_ne_zero (linear_slit hd hw)

theorem term_diff (hd : 1 ≤ d) (hw : w ∈ region) : DifferentiableAt ℂ (term d) w :=
  (Complex.hasDerivAt_log (linear_slit hd hw)).differentiableAt.comp w
    (by unfold linear; fun_prop)

@[simp] theorem term_zero (d : ℝ) : term d 0 = 0 := by simp [term,linear]

theorem term_star (hd : 1 ≤ d) (hw : w ∈ region) :
    term d (star w) = star (term d w) := by
  have h : linear d (star w) = star (linear d w) := by simp [linear, mul_comm]
  rw [term, h, term, Complex.star_def]
  exact Complex.log_conj _ (Complex.slitPlane_arg_ne_pi (linear_slit hd hw))

theorem log_lipschitz {x y : ℂ} (hx : 1/2 ≤ x.re) (hy : 1/2 ≤ y.re) :
    ‖Complex.log y - Complex.log x‖ ≤ 2 * ‖y-x‖ := by
  let U := {z : ℂ | 1/2 ≤ z.re}
  have hc : Convex ℝ U := convex_halfSpace_ge Complex.reLm.isLinear _
  refine hc.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun z => z⁻¹)
    (fun z hz => (Complex.hasDerivAt_log (Or.inl (lt_of_lt_of_le (by norm_num) hz))).hasDerivWithinAt)
    ?_ hx hy
  intro z hz
  have hp : 1/2 ≤ ‖z‖ := le_trans (show 1/2 ≤ z.re from hz) (Complex.re_le_norm z)
  rw [norm_inv, inv_le_comm₀ (by linarith) (by norm_num)]
  simpa using hp

theorem term_dist (ha : 1 ≤ a) (hd : a ≤ d) (hw : w ∈ region) :
    ‖term a w - term d w‖ ≤ 2 * ‖w‖ * (coeff a - coeff d) := by
  refine (log_lipschitz (linear_re (ha.trans hd) hw) (linear_re ha hw)).trans ?_
  rw [linear,linear, add_sub_add_left_eq_sub, ← sub_mul, ← Complex.ofReal_sub, norm_mul,
    Complex.norm_of_nonneg (sub_nonneg.mpr (coeff_le ha hd))]
  exact le_of_eq (by ring)

theorem term_mono (ha : 1 ≤ a) (hd : a ≤ d) (hw : 0 ≤ w.re) :
    (term d w).re ≤ (term a w).re := by
  have hp := (coeff_pos (ha.trans hd)).le
  have hm := coeff_le ha hd
  rw [term,term,Complex.log_re,Complex.log_re]
  refine Real.log_le_log (norm_pos_iff.mpr (linear_ne (ha.trans hd)
    (show -1 < w.re by linarith))) ?_
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [Complex.sq_norm,Complex.normSq_apply,linear]
  have hh := mul_le_mul_of_nonneg_right hm hw
  have h₁ := pow_le_pow_left₀ hp hm 2
  nlinarith [mul_nonneg hp hw, mul_le_mul_of_nonneg_right h₁ (sq_nonneg w.im)]

theorem term_nonneg (hd : 1 ≤ d) (hw : 0 ≤ w.re) : 0 ≤ (term d w).re := by
  rw [term,Complex.log_re]
  refine Real.log_nonneg (le_trans ?_ (Complex.re_le_norm _))
  simp [linear,mul_nonneg (coeff_pos hd).le hw]

end Quench.Potts.Factor
end
