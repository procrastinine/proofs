module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Fourier symbols for a finite abelian spin lattice

Each displacement has its own symbol. Pairwise overlaps of these symbols
are bounded from below even when the bonds are not equivalent.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset
open scoped ComplexConjugate

variable {Γ : Type} [Fintype Γ] [AddCommGroup Γ]


abbrev Mode (Γ : Type) [AddCommGroup Γ] := AddChar Γ ℂ

def volume (Γ : Type) [Fintype Γ] : ℝ := Fintype.card Γ

theorem vol_pos (Γ : Type) [Fintype Γ] [Nonempty Γ] : 0 < volume Γ := by
  unfold volume
  exact_mod_cast Fintype.card_pos

omit [Fintype Γ] in
def step (e : Γ) (k : Mode Γ) : ℝ := 1-(k e).re

omit [Fintype Γ] in
theorem step_zero (e : Γ) : step e 0 = 0 := by simp [step]

omit [Fintype Γ] in
theorem zero_step (k : Mode Γ) : step 0 k = 0 := by simp [step]

theorem step_range (e : Γ) (k : Mode Γ) : 0 ≤ step e k ∧ step e k ≤ 2 := by
  have h := abs_le.mp ((Complex.abs_re_le_norm (k e)).trans_eq (k.norm_apply e))
  unfold step
  constructor <;> linarith only [h.1,h.2]

theorem step_nonneg (e : Γ) (k : Mode Γ) : 0 ≤ step e k := (step_range e k).1
theorem step_le (e : Γ) (k : Mode Γ) : step e k ≤ 2 := (step_range e k).2

theorem step_sq (e : Γ) (k : Mode Γ) : ‖1-k e‖^2 = 2*step e k := by
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,norm_one,k.norm_apply,one_mul,Complex.conj_re,step]
  ring

theorem cos_sum {e : Γ} (he : e ≠ 0) : ∑ k : Mode Γ, (k e).re = 0 := by
  rw [←Complex.re_sum,AddChar.sum_apply_eq_zero_iff_ne_zero.mpr he,Complex.zero_re]

theorem cos_sum_nonneg (e : Γ) : 0 ≤ ∑ k : Mode Γ, (k e).re := by
  by_cases h : e = 0
  · simp [h]
  exact (cos_sum h).ge

theorem sum_step {e : Γ} (he : e ≠ 0) : ∑ k, step e k = volume Γ := by
  simp [step,sum_sub_distrib,cos_sum he,volume,Mode]

theorem overlap {e m : Γ} (he : e ≠ 0) (hm : m ≠ 0) :
    volume Γ ≤ ∑ k, step m k * step e k := by
  have hf (k : Mode Γ) :
      step m k * step e k = step m k - (k e).re + ((k (m+e)).re+(k (m-e)).re)/2 := by
    rw [sub_eq_add_neg m e,k.map_add_eq_mul,k.map_add_eq_mul,k.map_neg_eq_conj,
      Complex.mul_re,Complex.mul_re,Complex.conj_re,Complex.conj_im,step,step]
    ring
  simp only [hf,sum_add_distrib,sum_sub_distrib,sum_step hm,cos_sum he,←sum_div]
  linarith only [cos_sum_nonneg (m+e),cos_sum_nonneg (m-e)]



theorem volume_complex (Γ : Type) [Fintype Γ] :
    (volume Γ:ℂ) = (Fintype.card Γ:ℂ) := by simp [volume]

theorem weighted_cauchy {ι : Type} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (f g : ι → ℝ) :
    (∑ i, w i * (f i*g i))^2 ≤ (∑ i, w i * (f i)^2) * (∑ i, w i * (g i)^2) := by
  have he (i : ι) (x y : ℝ) :
      Real.sqrt (w i) * x * (Real.sqrt (w i) * y) = w i * (x*y) := by
    rw [mul_mul_mul_comm,←sq,Real.sq_sqrt (hw i)]
  simpa only [he,mul_pow,Real.sq_sqrt (hw _)] using sum_mul_sq_le_sq_mul_sq univ
    (fun i => Real.sqrt (w i)*f i) (fun i => Real.sqrt (w i)*g i)

theorem weighted_square {ι : Type} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (f : ι → ℝ) :
    (∑ i, w i * f i)^2 ≤ (∑ i, w i) * (∑ i, w i * (f i)^2) := by
  simpa using weighted_cauchy hw (fun _ => 1) f

end Squeezing.GraphEnergy.Clipped
