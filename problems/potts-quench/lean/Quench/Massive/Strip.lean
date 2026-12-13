module

public import Quench.Massive.Period
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Moving a Fourier integral within a periodic strip
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace Quench.Bethe.Massive

variable {n j : ℕ} {r a b : ℝ} {z c : ℂ}

/-- A periodic analytic function with a bound on a closed horizontal strip. -/
structure Strip (f : ℂ → ℂ) (b M : ℝ) : Prop where
  periodic : ∀ z, |z.im| ≤ b → f (z+1) = f z
  diff : ∀ z, |z.im| ≤ b → DifferentiableAt ℂ f z
  bound : ∀ z, |z.im| ≤ b → ‖f z‖ ≤ M

def slice (f : ℂ → ℂ) (t : ℝ) (z : ℂ) := f (z.re + (t:ℂ)*Complex.I)
def decay (b : ℝ) := exp (-2*π*b)

theorem decay_pos (b : ℝ) : 0 < decay b := exp_pos _

theorem decay_lt (hb : 0 < b) : decay b < 1 := by
  rw [decay,Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) pi_pos) hb

namespace Strip

variable {f : ℂ → ℂ} {M t : ℝ}
variable (hf : Strip f b M)
include hf

theorem translate (ht : |t| ≤ b) (m : ℤ) :
    coeff f m = ∫ x : ℝ in 0..1,
      harmonic (-m) (x+(t:ℂ)*Complex.I) * f (x+(t:ℂ)*Complex.I) := by
  let g (z : ℂ) := harmonic (-m) z * f z
  have h₁ (u : ℝ) (hu : u ∈ Set.uIcc 0 t) : |u| ≤ b := by
    rw [Set.mem_uIcc] at hu
    rw [abs_le] at ht ⊢
    rcases hu with hu|hu <;> constructor <;> linarith
  have hd : DifferentiableOn ℂ g (Set.uIcc (0:ℝ) 1 ×ℂ Set.uIcc (0:ℝ) t) := by
    intro z hz
    exact ((show DifferentiableAt ℂ (harmonic (-m)) z by unfold harmonic; fun_prop).mul
      (hf.diff _ (h₁ _ hz.2))).differentiableWithinAt
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g 0 ⟨1,t⟩ hd
  simp only [Complex.zero_re,Complex.zero_im,Complex.ofReal_zero,Complex.ofReal_one,
    zero_mul,add_zero,zero_add] at h
  have he : (∫ u : ℝ in 0..t, g (1+(u:ℂ)*Complex.I)) =
      ∫ u : ℝ in 0..t, g ((u:ℂ)*Complex.I) := by
    apply intervalIntegral.integral_congr
    intro u hu
    change g (1+(u:ℂ)*Complex.I) = _
    rw [add_comm]
    exact congrArg₂ (· * ·) (harmonic_periodic _ _) (hf.periodic _ (by simpa using h₁ u hu))
  rw [he,add_sub_cancel_right] at h
  exact sub_eq_zero.mp h

theorem slice_coeff (ht : |t| ≤ b) (m : ℤ) :
    coeff (slice f t) m = coeff f m * harmonic m ((t:ℂ)*Complex.I) := by
  rw [hf.translate ht,← intervalIntegral.integral_mul_const,coeff]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [slice,Complex.ofReal_re,harmonic_add]
  have hx : harmonic (-m) ((t:ℂ)*Complex.I) * harmonic m ((t:ℂ)*Complex.I) = 1 := by
    rw [harmonic_neg,mul_comm,harmonic_mul]
  rw [mul_right_comm _ (f _),mul_assoc (harmonic (-m) x),hx,mul_one]

theorem estimate (hb : 0 ≤ b) (m : ℤ) :
    ‖coeff f m‖ ≤ M * decay b ^ m.natAbs := by
  let u := if m < 0 then b else -b
  have hu : |u| ≤ b := by unfold u; split <;> simp [abs_of_nonneg hb]
  have hm : (m:ℝ)*u = -((m.natAbs:ℝ)*b) := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    unfold u
    split
    · rename_i h
      rw [abs_of_neg (by exact_mod_cast h : (m:ℝ) < 0)]
      ring
    rename_i h
    rw [abs_of_nonneg (by exact_mod_cast le_of_not_gt h : (0:ℝ) ≤ m)]
    ring
  have he (x : ℝ) : ‖harmonic (-m) (x+(u:ℂ)*Complex.I)‖ = decay b ^ m.natAbs := by
    rw [harmonic_norm,decay,← exp_nat_mul]
    simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,
      Complex.I_re,mul_one,mul_zero,add_zero,zero_add,Int.cast_neg]
    congr 1
    linear_combination 2*π*hm
  rw [hf.translate hu]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (C := M * decay b ^ m.natAbs)
    (f := fun x => harmonic (-m) (x+(u:ℂ)*Complex.I)*f (x+(u:ℂ)*Complex.I))
    (fun x _ => by
      rw [norm_mul,he,mul_comm]
      exact mul_le_mul_of_nonneg_right (hf.bound _ (by simpa using hu))
        (pow_nonneg (decay_pos _).le _))
  simpa using h

end Strip

end Quench.Bethe.Massive
end
