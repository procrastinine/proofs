module

public import Squeezing.WaveQuantumHPCoefficients

@[expose] public section

/-!
# Ladder identities on the whole number space
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

namespace Spin
open scoped InnerProductSpace ENNReal
open Complex (I)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} {e : HilbertBasis (Config ι) ℂ E}
variable {A B : Observable ι ℂ} {X Y : E →L[ℂ] E} {K : ℝ}

namespace HP
variable {i j : ι} {α β : ℕ → ℕ} {f g : ℕ → ℝ} {M : ℕ}

def axial (M : ℕ) (i : ι) := shift i id (level M)
def plus (M : ℕ) (i : ι) := shift i (fun n => n+1) (amplitude M)
def minus (M : ℕ) (i : ι) := shift i (fun n => n-1) (reverse M)

theorem axial_apply (M : ℕ) (i : ι) (v : Config ι → ℂ) (m : Config ι) :
    axial M i v m = (level M (m i):ℂ)*v m := by
  rw [axial,shift_apply,jump_id]

theorem plus_apply (M : ℕ) (i : ι) (v : Config ι → ℂ) (m : Config ι) :
    plus M i v m = (amplitude M (m i):ℂ)*v (raise i m) := rfl

theorem minus_apply (M : ℕ) (i : ι) (v : Config ι → ℂ) (m : Config ι) :
    minus M i v m = (reverse M (m i):ℂ)*v (lower i m) := rfl

theorem plus_minus (M : ℕ) (i : ι) (v : Config ι → ℂ) (m : Config ι) :
    (plus M i*minus M i) v m = (amplitude M (m i)^2:ℝ)*v m := by
  rw [mul_apply_eq_comp,plus_apply,minus_apply,lower_raise,raise_at,reverse_succ,
    Complex.ofReal_pow,sq,mul_assoc]

theorem minus_plus (M : ℕ) (i : ι) (v : Config ι → ℂ) (m : Config ι) :
    (minus M i*plus M i) v m = (reverse M (m i)^2:ℝ)*v m := by
  rw [mul_apply_eq_comp,minus_apply,plus_apply]
  by_cases h : m i=0
  · simp [h,reverse_zero]
  rw [raise_lower _ _ (Nat.pos_of_ne_zero h),lower_at,reverse,ite_eq_right h,
    Complex.ofReal_pow,sq,mul_assoc]

theorem ladder_comm (M : ℕ) (i : ι) : bracket (plus M i) (minus M i) = axial M i := by
  apply LinearMap.ext
  intro v
  funext m
  rw [bracket,LinearMap.sub_apply,Pi.sub_apply,plus_minus,minus_plus,axial_apply,
    ←sub_mul,←Complex.ofReal_sub,amplitude_difference]

theorem axial_comm (M : ℕ) (i : ι) (α : ℕ → ℕ) (f : ℕ → ℝ) (z : ℝ)
    (h : ∀ n, (level M n-level M (α n))*f n = z*f n) :
    bracket (axial M i) (shift i α f) = (z:ℂ) • shift i α f := by
  apply LinearMap.ext
  intro v
  funext m
  rw [bracket,LinearMap.sub_apply,Pi.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,
    axial_apply,shift_apply,shift_apply,axial_apply,jump_at,LinearMap.smul_apply,Pi.smul_apply,
    smul_eq_mul]
  have hh := congrArg Complex.ofReal (h (m i))
  simp only [Complex.ofReal_sub,Complex.ofReal_mul] at hh
  rw [shift_apply,←mul_assoc (z:ℂ),←hh]
  ring

theorem axial_plus (M : ℕ) (i : ι) : bracket (axial M i) (plus M i) = (2:ℂ) • plus M i := by
  simpa only [plus,Complex.ofReal_ofNat] using
    axial_comm M i (fun n => n+1) (amplitude M) 2 (level_step M)

theorem axial_minus (M : ℕ) (i : ι) :
    bracket (axial M i) (minus M i) = (-2:ℂ) • minus M i := by
  simpa only [minus,Complex.ofReal_neg,Complex.ofReal_ofNat] using
    axial_comm M i (fun n => n-1) (reverse M) (-2) (reverse_step M)

theorem axial_realize (M : ℕ) (i : ι) (e : HilbertBasis (Config ι) ℂ E) :
    ∃ X, Realizes e (axial M i) X ∧ ‖X‖ ≤ M :=
  shift_realize i _ _ (fixed_inj _ _) (Nat.cast_nonneg M) (level_abs M) e

theorem plus_realize (M : ℕ) (i : ι) (e : HilbertBasis (Config ι) ℂ E) :
    ∃ X, Realizes e (plus M i) X ∧ ‖X‖ ≤ M :=
  shift_realize i _ _ (fun _ _ _ _ h => raise_injective i h)
    (Nat.cast_nonneg M) (amplitude_abs M) e

theorem minus_realize (M : ℕ) (i : ι) (e : HilbertBasis (Config ι) ℂ E) :
    ∃ X, Realizes e (minus M i) X ∧ ‖X‖ ≤ M :=
  shift_realize i _ _ (lower_inj _ (reverse_zero M)) (Nat.cast_nonneg M) (reverse_abs M) e

variable [CompleteSpace E]

theorem axial_star (h : Realizes e (axial M i) X) : star X = X := by
  classical
  apply star_eq e
  intro m n
  rw [h.coeff_apply,h.coeff_apply,axial_apply,axial_apply,coeff_basis,coeff_basis]
  by_cases he : m=n
  · subst m
    simp
  simp [he,Ne.symm he]

theorem plus_star (h : Realizes e (plus M i) X) (h' : Realizes e (minus M i) Y) :
    star X = Y := by
  classical
  apply star_eq e
  intro m n
  rw [h.coeff_apply,h'.coeff_apply,plus_apply,minus_apply,coeff_basis,coeff_basis]
  by_cases he : raise i n=m
  · subst m
    simp [lower_raise,raise_at,reverse_succ]
  rw [ite_eq_right he,mul_zero]
  by_cases he' : lower i m=n
  · have h0 : m i=0 := by
      by_contra hh
      exact he (by rw [←he',raise_lower _ _ (Nat.pos_of_ne_zero hh)])
    simp [h0,reverse_zero]
  simp [he']

end HP
end Spin
end Squeezing.WaveQuantum
