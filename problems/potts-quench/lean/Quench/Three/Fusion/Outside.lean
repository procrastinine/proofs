module

public import Quench.Three.Fusion.Central

/-!
# Two outer edges of the crossed transfer

At real part two the affine relation controls C by the reciprocal
of the physical transfer on its centre line. At real part five
halves the exact translation formula gives exponentially decreasing
excess above a constant at large imaginary parts.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Real Inversion

variable {n : ℕ} {t : ℂ}

theorem coth_bound {x : ℝ} (hx : 1 ≤ 2*x) :
    cosh x / sinh x ≤ exp (4 * exp (-(2*x))) := by
  have he : 2 ≤ exp (2*x) := by linarith [add_one_le_exp (2*x)]
  have he' : 0 < exp (2*x)-1 := by linarith
  have eq : cosh x / sinh x = (exp (2*x)+1)/(exp (2*x)-1) := by
    rw [cosh_eq, sinh_eq, div_div_div_cancel_right₀ two_ne_zero,
      ← mul_div_mul_right _ _ (exp_pos x).ne', add_mul, sub_mul, ← exp_add,
      ← exp_add, neg_add_cancel, exp_zero, ← two_mul]
  refine le_trans ?_ (add_one_le_exp _)
  rw [eq, exp_neg, div_le_iff₀ he']
  field_simp
  linarith

theorem inv_scale_bound (h : t.re = 0) (hy : 1 ≤ |t.im|) :
    ‖(scale t)⁻¹‖ ≤ exp (4 * exp (-π*|t.im|)) := by
  rw [norm_inv, scale_imag h, inv_div, ← cosh_abs, abs_sinh, abs_mul,
    abs_of_pos (by positivity : 0 < π/2), show -π * |t.im| = -(2*(π/2*|t.im|)) by ring]
  exact coth_bound (by nlinarith [pi_gt_three])

theorem root_three_le : √3 ≤ 6 := by
  nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

namespace Level

variable (L : Level n) (β : Bulk ell)

theorem C_far_bound (hn : 0 < n) (h : t.re = 5/2) (hy : 1 ≤ |t.im|) :
    ‖L.C β t‖ ≤ exp (log 6 + n*(8*exp (-π*|t.im|))) := by
  let s := t-5/2
  have hs : s.re = 0 := by simp [s,h]
  have hi : s.im = t.im := by simp [s]
  have hc := L.C_far_edge β hs
  rw [show s+5/2 = t by unfold s; ring] at hc
  rw [hc, norm_mul, parityFactor_norm, one_mul, norm_mul, norm_pow, exp_add, exp_log (by norm_num : (0:ℝ)<6)]
  refine mul_le_mul ((L.B_bound β hn (by simp [strip,hs])).trans root_three_le) ?_
    (by positivity) (by norm_num)
  refine (pow_le_pow_left₀ (norm_nonneg _) (inv_scale_bound hs (by simpa [hi] using hy)) _).trans_eq ?_
  rw [← exp_nat_mul, hi]
  push_cast
  ring_nf

theorem C_outer_product (hn : 0 < n) (h : t.re = 2) :
    ‖L.B β (t-2)‖ * ‖L.C β t‖ ≤ 3 := by
  let s := t-3/2
  have hs : s.re = 1/2 := by simp [s,h]; norm_num
  have ha := L.affine β hn (by rw [hs]; norm_num : 0 < s.re) hs.le
  rw [show s+3/2 = t by unfold s; ring, show s-1/2 = t-2 by unfold s; ring] at ha
  rw [← norm_mul, ha]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, parityFactor_norm, one_mul, norm_pow, scale_edge hs, one_pow]
  have hz := L.z_bound hn (t := s-1) (by norm_num [strip,hs])
  linarith

theorem B_julia (hn : 0 < n) (h : t.re = 0) :
    1 - (4*L.deficit β/π) * exp (π*|t.im|) ≤ ‖L.B β t‖ := by
  have hp : t+1/2 ∈ Pick.strip := by norm_num [Pick.strip,h]
  have hj := L.reduced_julia β hn ell_three ell_pos.le ell_upper hp
  have hr : (t+1/2).re = 1/2 := by simp [h]
  have hi : (t+1/2).im = t.im := by simp
  rw [hr, hi, show π*(1/2) = π/2 by ring, sin_pi_div_two, div_one] at hj
  have he := (norm_sub_norm_le (1:ℂ) _).trans hj
  rw [norm_one] at he
  exact le_trans (by linarith : _ ≤ ‖L.reduced β (t+1/2)‖)
    (L.reduced_le_B β (by simp [strip,h]))

theorem C_outer_bound (hn : 0 < n) (h : t.re = 2)
    (hδ : (4*L.deficit β/π)*exp (π*|t.im|) ≤ 1/2) : ‖L.C β t‖ ≤ 6 := by
  have hb := L.B_julia β hn (t := t-2) (by simp [h])
  rw [show (t-2).im = t.im by simp] at hb
  have hb' : 1/2 ≤ ‖L.B β (t-2)‖ := by linarith
  have hp := (mul_le_mul_of_nonneg_right hb' (norm_nonneg _)).trans (L.C_outer_product β hn h)
  linarith

end Level

end Quench.Potts.Three.Spectral
end
