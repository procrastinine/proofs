module

public import Quench.Three.Contour.HarmonicBox
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# An exponential barrier between vertical sides

The real part of a complex exponential has a cosine factor across
the rectangle. When that factor has a positive lower bound, estimates
with either exponential dependence on height pass through the interior.
-/

@[expose] public section
noncomputable section

open Filter Topology
namespace Quench.Potts.HarmonicBox

open Real

def wave (k m s : ℝ) (z : ℂ) :=
  Complex.exp (((k:ℂ) * s) + Complex.I * k * (z-m))

def barrier (p q k m s t : ℝ) (z : ℂ) :=
  (p : ℂ) + q * (wave k m s z + wave (-k) m t z)

def profile (k s t y : ℝ) := exp (k*(s-y)) + exp (k*(y-t))

theorem wave_re (k m s : ℝ) (z : ℂ) :
    (wave k m s z).re = exp (k*(s-z.im)) * cos (k*(z.re-m)) := by
  rw [wave, Complex.exp_re]
  simp [mul_sub]
  exact Or.inl (sub_eq_add_neg _ _).symm

theorem barrier_re (p q k m s t : ℝ) (z : ℂ) :
    (barrier p q k m s t z).re = p + q * cos (k*(z.re-m)) * profile k s t z.im := by
  rw [barrier, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re, wave_re, wave_re,
    show -k*(z.re-m) = -(k*(z.re-m)) by ring, cos_neg,
    show -k*(t-z.im) = k*(z.im-t) by ring, profile]
  ring

theorem profile_pos (k s t y : ℝ) : 0 < profile k s t y := by
  unfold profile
  positivity

theorem cosine_lower {k m r x : ℝ} (hk : 0 ≤ k) (hr : k*r < π/2) (hx : |x-m| ≤ r) :
    cos (k*r) ≤ cos (k*(x-m)) := by
  rw [← cos_abs (k*(x-m)), abs_mul, abs_of_nonneg hk]
  exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
    (mul_le_mul_of_nonneg_left hx hk)

theorem profile_maximum {a b c d p q k m s t r : ℝ} {z : ℂ} {f : ℂ → ℂ}
    (hq : 0 ≤ q) (hk : 0 ≤ k) (hr : 0 ≤ r) (hw : k*r < π/2)
    (ha : m-r ≤ a) (hb : b ≤ m+r)
    (hf : ∀ z ∈ box a b c d, DifferentiableAt ℂ f z)
    (he : ∀ z ∈ box a b c d, z.re = a ∨ z.re = b ∨ z.im = c ∨ z.im = d →
      ‖f z‖ ≤ exp (p + q * profile k s t z.im)) (hz : z ∈ box a b c d) :
    ‖f z‖ ≤ exp (p + q / cos (k*r) * profile k s t z.im) := by
  have hc : 0 < cos (k*r) := cos_pos_of_mem_Ioo
    ⟨by linarith [pi_pos, mul_nonneg hk hr], hw⟩
  let g := barrier p (q / cos (k*r)) k m s t
  have hg : Differentiable ℂ g := by unfold g barrier wave; fun_prop
  refine (maximum hf hg ?_ hz).trans ?_
  · rintro u ⟨h₁,h₂,h₃,h₄⟩ hu
    have hx : |u.re-m| ≤ r := by rw [abs_le]; constructor <;> linarith
    refine (he u ⟨h₁,h₂,h₃,h₄⟩ hu).trans (exp_le_exp.mpr ?_)
    unfold g
    rw [barrier_re]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (profile_pos _ _ _ _).le)
    exact calc
      q = q / cos (k*r) * cos (k*r) := (div_mul_cancel₀ _ hc.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (cosine_lower hk hw hx) (by positivity)
  unfold g
  rw [barrier_re, exp_le_exp]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) (cos_le_one _)) (profile_pos _ _ _ _).le)

end Quench.Potts.HarmonicBox
end
