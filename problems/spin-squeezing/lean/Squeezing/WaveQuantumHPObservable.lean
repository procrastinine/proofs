module

public import Squeezing.WaveQuantumHPCut
public import Squeezing.WaveQuantumHPFormula
public import Squeezing.WaveQuantumSpinProbes

@[expose] public section

/-!
# Applying the occupation estimates to exact spin measurements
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

variable {u v : Config ι → ℂ} {a b L R : ℝ} {k r : ℕ}

variable {l : ι} {w : Config ι → ℝ} {c d : ℝ}

variable {J U : ℝ}

variable {S : Spins ι (E →L[ℂ] E)} {x y : E}

theorem longitudinal_error (hm : 0 < M) (n : ℕ) :
    |longitudinal M n-1| ≤ (n+1:ℝ)/size M := by
  have hp : 0 < (M:ℝ) := by positivity
  rw [longitudinal,level,size]
  split
  next h =>
    rw [abs_le]
    constructor <;> field_simp <;> linarith [Nat.cast_nonneg (α:=ℝ) n]
  next h =>
    rw [mul_zero,zero_sub,abs_neg,abs_one,le_div_iff₀ (by positivity)]
    have hn : (M:ℝ) ≤ n := by exact_mod_cast le_of_not_ge h
    linarith

theorem Representation.longitudinal_error (h : Representation M e S) (hm : 0 < M)
    (h2 : Limited ((create i^2) (coeff e x)) (L^2)) :
    ‖S i .x x-x‖ ≤ L^2/size M := by
  have hp := size_pos hm
  apply norm_of_limited (e:=e) (by positivity)
  intro T
  rw [div_eq_inv_mul,mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left (local_moment h2 T) (sq_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro m _
  have he : coeff e (S i .x x-x) m =
      Complex.ofReal (HP.longitudinal M (m i)-1)*coeff e x m := by
    change ⟪e m,S i .x x-x⟫_ℂ = _
    rw [inner_sub_right]
    change coeff e (S i .x x) m-coeff e x m = _
    rw [(h i .x).coeff_apply,axial_matrix,mult_apply,Complex.ofReal_sub,Complex.ofReal_one,
      sub_mul,one_mul]
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,←mul_assoc _ _ (‖coeff e x m‖^2),
    ←mul_pow (size M)⁻¹]
  have ht := HP.longitudinal_error hm (m i)
  rw [div_eq_inv_mul] at ht
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht 2) (sq_nonneg _)

theorem Representation.signal (h : Representation M e S) (hm : 0 < M) (hx : ‖x‖ = 1)
    (h2 : Limited ((create i^2) (coeff e x)) (L^2)) :
    |covarianceForm (S i .x x) x-1| ≤ L^2/size M := by
  have he : covarianceForm x x = 1 := by
    simp [covarianceForm,inner_self_eq_norm_sq_to_K,hx]
  have hh := covariance_error (S i .x x) x x
  rw [he,hx,mul_one] at hh
  exact hh.trans (h.longitudinal_error hm h2)

def modified (M : ℕ) (R : ℝ) (r : ℕ) (i : ι) (a : Bool) :=
  freeField i a + restricted i i R r (fieldDiff M i a)

theorem field_residual (M : ℕ) (R : ℝ) (r : ℕ) (i : ι) (a : Bool) :
    actual M i a-modified M R r i a = residual i i R r (fieldDiff M i a) := by
  rw [modified,residual,←sub_sub,fieldDiff]

theorem Representation.close (h : Representation M e S) (hm : 0 < M)
    (hR : 4 ≤ R) (a : Bool)
    (hi : Limited ((create i^(2*k+2)) (coeff e x)) (L^(2*k+2)))
    (hy : coeff e y = modified M R r i a (coeff e x)) :
    ‖(Real.sqrt (size M):ℂ) • S i (axis a) x-y‖ ≤ 16*pairTail M R L k := by
  have ht := pairTail_nonneg M (by linarith : 0 < R) L k
  apply norm_of_limited (e:=e) (by positivity)
  have he := field_rare hm hR r a hi
  rw [←field_residual,actual_formula hm,LinearMap.sub_apply,←(h i (axis a)).smul,←hy] at he
  have hv : coeff e ((Real.sqrt (size M):ℂ) • S i (axis a) x-y) =
      coeff e (((Real.sqrt (size M):ℂ) • S i (axis a)) x)-coeff e y :=
    funext fun _ => inner_sub_right _ _ _
  rw [hv]
  exact he

end HP
end Spin
end Squeezing.WaveQuantum
