module

public import Quench.Three.Fusion.Affine
public import Quench.Potts.RowEnvelope
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Size dependence of the entire transfer

Every level admits an exponential envelope independent of its
momentum and charge. The estimate is used on horizontal segments
away from the possible singularities of the normalization.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Real Inversion

variable {n : ℕ} {t : ℂ}

theorem d_upper (t : ℂ) : ‖d t‖ ≤ 2 * exp (ell * |t.im|) := by
  rw [d, norm_mul, Complex.norm_ofNat]
  have h := Vertical.sin_bound (θ t)
  rw [θ_im, abs_mul, abs_of_pos ell_pos] at h
  gcongr

theorem d_lower (h : 1 ≤ |t.im|) : 1 ≤ ‖d t‖ := by
  have hs : 1/2 ≤ |sinh (θ t).im| := by
    rw [abs_sinh]
    refine le_trans ?_ (self_le_sinh_iff.mpr (abs_nonneg _))
    rw [θ_im, abs_mul, abs_of_pos ell_pos]
    exact le_trans (by unfold ell; linarith [pi_gt_three] : 1/2 ≤ ell)
      (le_mul_of_one_le_right ell_pos.le h)
  rw [d, norm_mul, Complex.norm_ofNat]
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, sin_norm]
  nlinarith [sq_abs (sinh (θ t).im), sq_nonneg (sin (θ t).re)]

theorem normW_lower (h : t ∈ strip) : 1 ≤ ‖normW t‖ := by
  let z : ℂ := Real.pi*t/3
  have h₁ : |z.re| ≤ π/3 := by
    have hr : |t.re| ≤ 1/2 := h
    have hz : z.re = π/3*t.re := by simp [z]; ring
    rw [hz, abs_mul, abs_of_pos (by positivity : 0 < π/3)]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  have hc := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) h₁
  rw [cos_abs, cos_pi_div_three] at hc
  rw [normW, norm_mul, Complex.norm_ofNat]
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, cos_norm]
  change _ ≤ 2 ^ 2 * (cos z.re ^ 2 + sinh z.im ^ 2)
  nlinarith [sq_nonneg (sinh z.im)]

theorem d_envelope (t : ℂ) : ‖d t‖ ≤ exp (2 * (1+|t.im|)) := by
  have hℓ : ell ≤ 2 := by unfold ell; linarith [pi_lt_four]
  refine (d_upper t).trans ?_
  rw [mul_add, mul_one, exp_add]
  exact mul_le_mul (by linarith [add_one_le_exp 2]) (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hℓ (abs_nonneg _))) (exp_pos _).le (exp_pos _).le

namespace Level

variable (L : Level n)

theorem V_envelope (t : ℂ) : ‖L.V t‖ ≤ exp (n * (128 * (1+|t.im|))) := by
  let e := exp (ell * |t.im|)
  have he : 0 < e := exp_pos _
  have ha : ‖d (1-t)‖ ≤ 2 * e := by simpa [e] using d_upper (1-t)
  have hb : ‖d t / D₃‖ ≤ 2 * e := by
    have hd : 1 ≤ ‖D₃‖ := by
      have h := congrArg norm D₃_sq
      rw [norm_pow, Complex.norm_ofNat] at h
      nlinarith [norm_nonneg D₃]
    rw [norm_div]
    exact (div_le_self (norm_nonneg _) hd).trans (d_upper t)
  rw [V, norm_mul, L.phase_norm, one_mul, hat]
  have hh := L.homogeneous_envelope (d (1-t)) (d t/D₃)
  norm_num [Colour] at hh
  refine hh.trans ?_
  rw [exp_nat_mul]
  rw [norm_div] at hb
  refine pow_le_pow_left₀ (by positivity) (le_trans
    (b := 3*((2*e+2*e)*(2*e+3*(2*e)))) ?_ ?_) _
  · gcongr
  rw [show 3*((2*e+2*e)*(2*e+3*(2*e))) = 96 * (e*e) by ring]
  have hℓ : ell ≤ 2 := by unfold ell; linarith [pi_lt_four]
  unfold e
  rw [← exp_add, mul_add, mul_one, exp_add 128]
  exact mul_le_mul (by linarith [add_one_le_exp 128]) (exp_le_exp.mpr (by
    nlinarith [abs_nonneg t.im])) (exp_pos _).le (exp_pos _).le

end Level

end Quench.Potts.Three.Spectral
end
