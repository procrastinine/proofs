module

public import Squeezing.VelocityGram
public import Mathlib.Analysis.Normed.Operator.Mul

@[expose] public section

/-!
# Bounds on a conjugated Hamiltonian from nested commutators

Left and right multiplication commute on the Banach algebra of operators.
Their exponential series give the iterated commutator expansion at
a real or an imaginary source. A factorial estimate makes the remainder
after the linear term uniform over a growing interval of sources.
-/

noncomputable section
namespace Squeezing.Velocity
open NormedSpace

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

def expo (D : A) (z : ℂ) := exp (z • D)

def iter (D H : A) : ℕ → A
  | 0 => H
  | n+1 => D*iter D H n-iter D H n*D

def Nested (D H : A) (R c : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ‖iter D H n‖ ≤ (n.factorial:ℝ)*R^2*(c/R)^n

theorem expo_add (D : A) (z w : ℂ) : expo D (z+w) = expo D z * expo D w := by
  rw [expo,add_smul]
  exact exp_add_of_commute_of_mem_ball (𝕂:=ℂ)
    (((Commute.refl D).smul_left z).smul_right w)
    (by rw [expSeries_radius_eq_top,Metric.eball_top_eq_univ]; exact Set.mem_univ _)
    (by rw [expSeries_radius_eq_top,Metric.eball_top_eq_univ]; exact Set.mem_univ _)

omit [CompleteSpace A] in
theorem expo_zero (D : A) : expo D 0 = 1 := by simp [expo]

def left (D : A) := ContinuousLinearMap.mul ℂ A D
def right (D : A) := (ContinuousLinearMap.mul ℂ A).flip D

theorem left_exponential (D H : A) : exp (left D) H = exp D * H := by
  let ev := ContinuousLinearMap.apply ℂ A H
  have h := (exp_series_hasSum_exp' (𝕂:=ℂ) (left D)).map ev.toAddMonoidHom ev.continuous
  have ht (n : ℕ) : ((left D)^n) H = D^n*H := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,ih,mul_assoc]
      rfl
  apply h.unique
  convert! (exp_series_hasSum_exp' (𝕂:=ℂ) D).mul_right H using 1
  funext n
  change (n.factorial:ℂ)⁻¹ • (((left D)^n) H) = ((n.factorial:ℂ)⁻¹ • D^n)*H
  rw [ht,smul_mul_assoc]

theorem right_exponential (D H : A) : exp (right D) H = H * exp D := by
  let ev := ContinuousLinearMap.apply ℂ A H
  have h := (exp_series_hasSum_exp' (𝕂:=ℂ) (right D)).map ev.toAddMonoidHom ev.continuous
  have ht (n : ℕ) : ((right D)^n) H = H*D^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ D,mul_apply_eq_comp,ih,←mul_assoc]
      rfl
  apply h.unique
  convert! (exp_series_hasSum_exp' (𝕂:=ℂ) D).mul_left H using 1
  funext n
  change (n.factorial:ℂ)⁻¹ • (((right D)^n) H) = H*((n.factorial:ℂ)⁻¹ • D^n)
  rw [ht,mul_smul_comm]

theorem expansion (D H : A) (z : ℂ) :
    HasSum (fun n : ℕ => (z^n/(n.factorial:ℂ)) • iter D H n)
      (expo D z * H * expo D (-z)) := by
  let L := left (z • D)
  let R := right ((-z) • D)
  have hc : Commute L R := by
    apply ContinuousLinearMap.ext
    intro X
    change (z • D)*(X*((-z) • D)) = ((z • D)*X)*((-z) • D)
    exact (mul_assoc ..).symm
  have he : exp (L+R) H = expo D z * H * expo D (-z) := by
    rw [exp_add_of_commute_of_mem_ball (𝕂:=ℂ) hc
      (by rw [expSeries_radius_eq_top,Metric.eball_top_eq_univ]; exact Set.mem_univ _)
      (by rw [expSeries_radius_eq_top,Metric.eball_top_eq_univ]; exact Set.mem_univ _),
      mul_apply_eq_comp,left_exponential,right_exponential,mul_assoc]
    rfl
  have ht (n : ℕ) : ((L+R)^n) H = z^n • iter D H n := by
    induction n with
    | zero => simp [iter]
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp,ih,pow_succ,iter]
      change (z • D)*(z^n • _) + (z^n • _)*((-z) • D) = _
      simp only [mul_smul_comm,smul_mul_assoc,smul_smul,smul_sub]
      module
  let ev := ContinuousLinearMap.apply ℂ A H
  rw [←he]
  convert! (exp_series_hasSum_exp' (𝕂:=ℂ) (L+R)).map ev.toAddMonoidHom ev.continuous using 1
  funext n
  change (z^n/(n.factorial:ℂ)) • iter D H n = (n.factorial:ℂ)⁻¹ • (((L+R)^n) H)
  rw [ht,smul_smul,div_eq_mul_inv,mul_comm]

theorem remainder_sum (D H : A) (z : ℂ) :
    HasSum (fun n : ℕ => (z^(n+2)/((n+2).factorial:ℂ)) • iter D H (n+2))
      (expo D z * H * expo D (-z) - (H+z • (D*H-H*D))) := by
  rw [hasSum_nat_add_iff (f:=fun n => (z^n/(n.factorial:ℂ)) • iter D H n)]
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero]
  simpa [iter] using! expansion D H z

variable {D H : A} {R c : ℝ} {z : ℂ}

omit [CompleteSpace A] in
theorem Nested.term (w : Nested D H R c) (hr : 0 < R) (hc : 0 ≤ c)
    (hz : 2*c*‖z‖ ≤ R) (n : ℕ) :
    ‖(z^(n+2)/((n+2).factorial:ℂ)) • iter D H (n+2)‖ ≤
      c^2*‖z‖^2*(1/2)^n := by
  rw [norm_smul,norm_div,norm_pow,Complex.norm_natCast]
  have hf : (0:ℝ) < (n+2).factorial := by exact_mod_cast Nat.factorial_pos _
  refine (mul_le_mul_of_nonneg_left (w (n+2) (by omega)) (by positivity)).trans ?_
  have h : ‖z‖*c/R ≤ 1/2 := by rw [div_le_iff₀ hr]; linarith only [hz]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : 0 ≤ ‖z‖*c/R) h n)
    (show 0 ≤ c^2*‖z‖^2 by positivity))
  simp only [pow_add,div_pow,mul_pow]
  field_simp

theorem Nested.remainder (w : Nested D H R c) (hr : 0 < R) (hc : 0 ≤ c)
    (hz : 2*c*‖z‖ ≤ R) :
    ‖expo D z * H * expo D (-z) - (H+z • (D*H-H*D))‖ ≤ 2*c^2*‖z‖^2 := by
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_left (c^2*‖z‖^2)
  refine ((remainder_sum D H z).norm_le_of_bounded hg (w.term hr hc hz)).trans_eq ?_
  ring

end Squeezing.Velocity
