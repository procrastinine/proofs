module

public import Quench.Three.Fusion.Reflection

/-!
# A closed system for the shifted eigenvalues

The remaining product equation for W follows by cancellation of the
bulk factors. In particular the squared moduli on the vertical edges
of the central strip are determined by values on its imaginary axis.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Complex Inversion

variable {n : ℕ} {t : ℂ}

theorem normW_product (t : ℂ) :
    normW (t-1/2) * normW (t+1/2) = (normW t - 1) * (normW t + 1) := by
  have hm : (Real.pi : ℂ) * (t-1/2)/3 = Real.pi*t/3 - (ell : ℂ) := by
    simp only [ell, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  have hp : (Real.pi : ℂ) * (t+1/2)/3 = Real.pi*t/3 + (ell : ℂ) := by
    simp only [ell, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  unfold normW
  rw [hm, hp, cos_sub, cos_add, sin_atom, cos_atom]
  linear_combination Complex.cos (Real.pi*t/3)^2 * D₃_sq -
    Complex.sin_sq_add_cos_sq (Real.pi*t/3)

namespace Level

variable (L : Level n)

theorem y_pair (h : t.im ≠ 0) :
    1 + L.y t = L.V t * L.V (t+1) / (normW t - 1)^(2*n) := by
  rw [L.y_formula h, f_pair, normW_one, add_sub_cancel]

theorem z_pair (h : t.im ≠ 0) :
    1 + L.z t = L.V (t+3) * L.V (t+4) / (normW t + 1)^(2*n) := by
  change 1 + L.y (t+3) = _
  rw [L.y_pair (by simpa using h), normW_step, show t+3+1 = t+4 by ring,
    show -normW t - 1 = -(normW t + 1) by ring, Even.neg_pow (even_two_mul _)]

theorem w_pair (t : ℂ) :
    L.w t = parityFactor n * (L.V (t+1/2) * L.V (t+7/2) / normW t ^ (2*n)) := by
  rw [L.w_formula, f_pair, normW_mid, sub_zero]

theorem product (h : t.im ≠ 0) :
    L.w (t-1/2) * L.w (t+1/2) = (1+L.y t)*(1+L.z t) := by
  rw [L.y_pair h, L.z_pair h, L.w_pair, L.w_pair,
    mul_mul_mul_comm (parityFactor n), parityFactor_sq, one_mul,
    show t-1/2+7/2 = t+3 by ring, sub_add_cancel,
    show t+1/2+1/2 = t+1 by ring, show t+1/2+7/2 = t+4 by ring,
    div_mul_div_comm, div_mul_div_comm, ← mul_pow, normW_product, mul_pow]
  ring

theorem product_strip (h : |t.re| < 1) :
    L.w (t-1/2) * L.w (t+1/2) = (1+L.y t)*(1+L.z t) := by
  have h' := abs_lt.mp h
  have hm : |(t-1/2).re| < 3/2 := by simp [abs_lt]; constructor <;> linarith
  have hp : |(t+1/2).re| < 3/2 := by simp [abs_lt]; constructor <;> linarith
  refine off_real (f := fun s => L.w (s-1/2) * L.w (s+1/2))
    (g := fun s => (1+L.y s)*(1+L.z s)) ?_ ?_ (fun _ h' => L.product h')
  · exact ((L.w_diff (.inl hm)).continuousAt.comp (f := fun z => z-1/2) (by fun_prop)).mul
      ((L.w_diff (.inl hp)).continuousAt.comp (f := fun z => z+1/2) (by fun_prop))
  exact (continuousAt_const.add (L.y_diff (.inl h)).continuousAt).mul
    (continuousAt_const.add (L.z_diff (.inl (by linarith))).continuousAt)

theorem mirror (h : t.re = 0) : t-1/2 = -star (t+1/2) := by
  apply Complex.ext <;> simp [h]

theorem z_abs_sq (hn : 0 < n) (h : t.re = 0) :
    ((‖L.z (t+1/2)‖ ^ 2 : ℝ) : ℂ) = 1 + L.w t := by
  rw [← L.second_strip hn (by simp [h]), mirror h, L.z_reflect,
    Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

theorem w_abs_sq (h : t.re = 0) :
    ((‖L.w (t+1/2)‖ ^ 2 : ℝ) : ℂ) = (1+L.y t)*(1+L.z t) := by
  rw [← L.product_strip (by simp [h]), mirror h, L.w_reflect,
    Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

theorem y_centre (hn : 0 < n) (h : t.re = 0) : ‖L.y t‖ ≤ 2 := by
  have hp : t ∈ strip := by simp [strip, h]
  have hs : ‖scale t‖ ≤ 1 := by
    rw [scale, tan_eq_sin_div_cos, norm_div, div_le_one (norm_pos_iff.mpr (scale_denom hp))]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [sin_norm, cos_norm]
    simp [h]
  exact (L.y_bound hn hp).trans (by
    simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hs (n := 2*n))
      (show (0 : ℝ) ≤ 2 by norm_num))

theorem w_edge (hn : 0 < n) (h : t.re = 1/2) : ‖L.w t‖ ≤ 3 := by
  let s := t-1/2
  have hs : s.re = 0 := by simp [s, h]
  have hw := congrArg norm (L.w_abs_sq hs)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_mul,
    show s+1/2 = t by unfold s; ring] at hw
  have hy : ‖1+L.y s‖ ≤ 3 := by
    have hh := norm_add_le (1 : ℂ) (L.y s)
    rw [norm_one] at hh
    linarith [L.y_centre hn hs]
  have hz : ‖1+L.z s‖ ≤ 3 := by
    have hh := norm_add_le (1 : ℂ) (L.z s)
    rw [norm_one] at hh
    linarith [L.z_bound hn (show s ∈ strip by simp [strip, hs])]
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 3), hw, sq]
  exact mul_le_mul hy hz (norm_nonneg _) (by norm_num)

end Level

end Quench.Potts.Three.Spectral
end
