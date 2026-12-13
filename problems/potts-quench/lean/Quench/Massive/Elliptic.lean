module

public import Quench.Massive.Splitting
public import Quench.Massive.Quadrature

/-!
# The analytic branch of the square root in the integrated-density coordinate
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace Quench.Bethe.Massive

variable {n j : ℕ} {r a b : ℝ} {z c : ℂ}

theorem profile_periodic (r : ℝ) : Function.Periodic (profile r) 1 := by
  intro z
  rw [profile,profile,harmonic_periodic 1,show -(z+1) = -z-1 by ring,(harmonic_periodic 1).sub_eq]

theorem profile_mean (hr : 0 < r) (hr' : r < 1) : mean (profile r) = corr r 0 := by
  have h := coeff_unique (h := fun k => (profileCoeff r k.natAbs:ℂ)) (profile_periodic r)
    (fun x => profile_expansion hr hr' (disk_of_height hr (by simpa using hr')))
  simpa [profileCoeff] using congrFun h 0

theorem disk_of_decay (hr : 0 < r) (hb : r < decay b) (hz : |z.im| ≤ b) : disk r z := by
  apply disk_of_height hr
  have h := mul_lt_mul_of_pos_right hb (exp_pos (2*π*|z.im|))
  rw [decay_translate] at h
  exact h.trans_le (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith [pi_pos]) (sub_nonneg.mpr hz)))

theorem slit {w : ℂ} (hw : ‖w‖ < 1) : 1+w ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  rw [Complex.add_re,Complex.one_re]
  linarith [neg_le_abs (w.re),Complex.abs_re_le_norm w]

theorem profile_diff (hz : disk r z) : DifferentiableAt ℂ (profile r) z := by
  unfold profile
  exact ((show DifferentiableAt ℂ (fun x => 1+(r:ℂ)*harmonic 1 x) z by
    unfold harmonic; fun_prop).cpow_const (slit hz.1)).mul
      ((show DifferentiableAt ℂ (fun x => 1+(r:ℂ)*harmonic 1 (-x)) z by
        unfold harmonic; fun_prop).cpow_const (slit hz.2))

theorem profile_ne (hz : disk r z) : profile r z ≠ 0 := by
  exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl
    (Complex.mem_slitPlane_iff_arg.mp (slit hz.1)).2))
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.mem_slitPlane_iff_arg.mp (slit hz.2)).2))

theorem profile_real (hr : 0 < r) (hr' : r < 1) (x : ℝ) :
    ∃ y : ℝ, 0 < y ∧ profile r x = y := by
  let w : ℂ := 1+(r:ℂ)*harmonic 1 (-x)
  have hz : disk r x := disk_of_height hr (by simpa using hr')
  have hw := Complex.mem_slitPlane_iff_arg.mp (slit hz.2)
  have he : (starRingEnd ℂ) w = 1+(r:ℂ)*harmonic 1 x := by
    simp only [w,harmonic,map_add,map_one,map_mul,Complex.conj_ofReal,← Complex.exp_conj,
      Int.cast_one,map_ofNat,Complex.conj_I,map_neg]
    ring_nf
  have hu := Complex.cpow_conj w (1/2) hw.1
  rw [he,map_div₀,map_one,map_ofNat] at hu
  refine ⟨Complex.normSq (w ^ (1/2:ℂ)),
    Complex.normSq_pos.mpr (Complex.cpow_ne_zero_iff.mpr (Or.inl hw.2)),?_⟩
  rw [profile,← Complex.mul_conj,hu,starRingEnd_self_apply,mul_comm]

theorem harmonic_pair (z : ℂ) :
    harmonic 1 z + harmonic 1 (-z) = 2*Complex.cos (2*(π*z)) := by
  unfold harmonic Complex.cos
  push_cast
  ring_nf

theorem profile_sq (r : ℝ) (z : ℂ) :
    profile r z ^ 2 = 1 + (r:ℂ)^2 + 2*r*Complex.cos (2*(π*z)) := by
  unfold profile
  rw [mul_pow,← Complex.cpow_mul_nat,← Complex.cpow_mul_nat]
  norm_num
  linear_combination (r:ℂ)^2 * harmonic_mul 1 z + (r:ℂ) * harmonic_pair z

variable {A B : ℝ}

theorem elliptic_periodic (A B : ℝ) : Function.Periodic (elliptic A B) 1 := by
  intro z
  rw [elliptic,elliptic,profile_periodic]

variable (hb : 0 < B) (ha : B < A)
include hb ha

theorem elliptic_mean : mean (elliptic A B) = bulk A B := by
  unfold elliptic bulk mean
  rw [intervalIntegral.integral_const_mul,Complex.ofReal_mul]
  exact congrArg _ (profile_mean (ratio_pos hb ha) (ratio_lt hb ha))

theorem elliptic_diff (h : ratio A B < decay b) (hz : |z.im| ≤ b) :
    DifferentiableAt ℂ (elliptic A B) z :=
  (profile_diff (disk_of_decay (ratio_pos hb ha) h hz)).const_mul _

theorem elliptic_ne (h : ratio A B < decay b) (hz : |z.im| ≤ b) : elliptic A B z ≠ 0 :=
  mul_ne_zero (by exact_mod_cast (height_pos hb ha).ne')
    (profile_ne (disk_of_decay (ratio_pos hb ha) h hz))

theorem elliptic_real (x : ℝ) : ∃ y : ℝ, 0 < y ∧ elliptic A B x = y := by
  obtain ⟨y,hy,h⟩ := profile_real (ratio_pos hb ha) (ratio_lt hb ha) x
  exact ⟨height A B * y,mul_pos (height_pos hb ha) hy,by rw [elliptic,h,Complex.ofReal_mul]⟩

theorem elliptic_sq (z : ℂ) :
    elliptic A B z ^ 2 =
      (A:ℂ)^2*Complex.cos (π*z)^2 + (B:ℂ)^2*Complex.sin (π*z)^2 := by
  have hp : (A:ℂ)+B ≠ 0 := by exact_mod_cast (by linarith : 0 < A+B).ne'
  rw [elliptic,mul_pow,profile_sq,Complex.cos_two_mul',height,ratio]
  push_cast
  field_simp
  linear_combination -2*((A:ℂ)^2+B^2) * Complex.cos_sq_add_sin_sq (π*z)

end Quench.Bethe.Massive
end
