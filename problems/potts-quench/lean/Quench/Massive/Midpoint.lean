module

public import Quench.Massive.Tail
public import Quench.Massive.Fourier

/-!
# The first Fourier pair on a complex shifted midpoint grid
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace Quench.Bethe.Massive

variable {n j : ℕ} {r a b : ℝ} {z c : ℂ}

theorem node_im (n : ℕ) (c : ℂ) (i : Fin n) : (node n c i).im = c.im / (2*n) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt i.isLt
  simp [node,div_eq_mul_inv,Complex.mul_im,offset_im]
  field_simp

theorem node_height (hn : 0 < n) (c : ℂ) (i : Fin n) :
    exp (2*π*|(node n c i).im|)^n = widthFactor c := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [← exp_nat_mul,widthFactor,node_im,abs_div,abs_of_pos (show 0 < (2:ℝ)*n by positivity)]
  congr 1
  field_simp

theorem node_disk (hr : 0 < r) (hn : 0 < n) (hq : r^n * widthFactor c < 1) (i : Fin n) :
    disk r (node n c i) := by
  apply disk_of_height hr
  by_contra! h
  have hh := one_le_pow₀ h (n := n)
  rw [mul_pow,node_height hn] at hh
  exact hq.not_ge hh

theorem first_pair (n : ℕ) (c : ℂ) :
    harmonic 1 (offset n c) + harmonic (-1) (offset n c) =
    (-1:ℂ)^(n+1) * (2*Complex.cos (π*c)) := by
  have he (c : ℂ) : harmonic 1 (offset n c) =
      (-1:ℂ)^(n+1) * Complex.exp (π * c * Complex.I) := by
    rw [harmonic,offset,Int.cast_one]
    rw [show 2 * (π:ℂ) * Complex.I * 1 * ((1 - n + c)/2) =
      (n:ℂ) * (-(π * Complex.I)) + π * Complex.I + π*c*Complex.I by ring,
      Complex.exp_add,Complex.exp_add,Complex.exp_nat_mul,Complex.exp_neg,Complex.exp_pi_mul_I]
    simp [pow_succ]
  have hs : harmonic (-1) (offset n c) = harmonic 1 (offset n (-c)) := by
    rw [harmonic_neg,harmonic_scale,harmonic_scale]
    suffices -(offset n c) = offset n (-c) + ((n-1:ℤ):ℂ) by
      rw [this,Int.cast_one,one_mul,one_mul,harmonic_add,harmonic_int,mul_one]
    rw [offset,offset]
    push_cast
    ring
  rw [hs,he,he,← mul_add,mul_neg,Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,
    Complex.sin_neg]
  ring

theorem coeff_bound (hr : 0 < r) (hr' : r < 1) (m : ℤ) :
    ‖(profileCoeff r m.natAbs : ℂ)‖ ≤ (1-r^2)⁻¹ * r ^ m.natAbs := by
  rw [Complex.norm_real,Real.norm_eq_abs,profileCoeff,abs_mul,abs_pow,abs_of_pos hr,mul_comm]
  exact mul_le_mul_of_nonneg_right (corr_bound hr hr' _) (by positivity)

theorem profile_average (hr : 0 < r) (hr' : r < 1) (hn : 0 < n)
    (hq : r^n * widthFactor c < 1) :
    ‖average n c (profile r) - corr r 0 -
      ((r:ℂ)^n * ((-1:ℂ)^(n+1) * corr r n) * (2*Complex.cos (π*c)))‖ ≤
      2*(1-r^2)⁻¹*(r^n * widthFactor c)^2*(1-r^n * widthFactor c)⁻¹ := by
  have h := second_order hn (c := c) (f := profile r)
    (h := fun m => (profileCoeff r m.natAbs : ℂ))
    (fun i => profile_expansion hr hr' (node_disk hr hn hq i))
    (coeff_bound hr hr') hr.le hq
  rw [Int.natAbs_neg,Int.natAbs_natCast,Int.natAbs_zero,← mul_add,first_pair] at h
  simp only [profileCoeff,pow_zero,one_mul,Complex.ofReal_mul,Complex.ofReal_pow] at h
  convert h using 2
  ring

end Quench.Bethe.Massive
end
