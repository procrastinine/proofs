module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# A trigonometric polynomial for simultaneous phase approximation

A product of binomial averages has nonnegative coefficients of total
mass one. Squaring its modulus gives a real test for agreement of the
phases, with a lower bound for the constant Fourier coefficient that
depends only on the degree and the number of coordinates.
-/

noncomputable section
namespace Squeezing.Homogeneous

open Filter
open scoped Topology ComplexConjugate

def phase (x : ℝ) := Complex.exp ((x:ℂ)*Complex.I)

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

@[simp] theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phase_re (x : ℝ) : (phase x).re = Real.cos x :=
  Complex.exp_ofReal_mul_I_re _

theorem phase_add (x y : ℝ) : phase (x+y) = phase x*phase y := by
  rw [phase,Complex.ofReal_add,add_mul,Complex.exp_add]
  rfl

theorem phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  rw [phase,phase,←Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,
    Complex.ofReal_neg,neg_mul,mul_neg]

theorem phase_sub (x y : ℝ) : phase (x-y) = phase x * conj (phase y) := by
  rw [sub_eq_add_neg,phase_add,phase_neg]

theorem phase_distance (x y : ℝ) : ‖phase x-phase y‖ = ‖phase (x-y)-1‖ := by
  rw [show phase x-phase y = (phase (x-y)-1)*phase y by
    rw [sub_mul,one_mul,←phase_add,sub_add_cancel],norm_mul,phase_norm,mul_one]

def atom (x : ℝ) (M : ℕ) := ((phase x+1)/2)^M

theorem atom_sq (x : ℝ) (M : ℕ) : ‖atom x M‖^2 = (1 - ‖phase x-1‖^2/4)^M := by
  have hi : ‖phase x+1‖^2 + ‖phase x-1‖^2 = 4 := by
    rw [norm_add_sq (𝕜:=ℂ),norm_sub_sq (𝕜:=ℂ),phase_norm,norm_one]
    ring
  rw [atom,norm_pow,←pow_mul,mul_comm M,pow_mul,norm_div,Complex.norm_ofNat,div_pow]
  congr 1
  linarith only [hi]

theorem atom_le (x : ℝ) (M : ℕ) : ‖atom x M‖ ≤ 1 := by
  rw [atom,norm_pow,norm_div,Complex.norm_ofNat]
  apply pow_le_one₀ (by positivity)
  have hi := norm_add_le (phase x) 1
  rw [phase_norm,norm_one] at hi
  linarith only [hi]

variable {ι : Type*} [Fintype ι]

def test (M : ℕ) (X : ι → ℝ) := ‖∏ i, atom (X i) M‖^2

theorem test_outside (M : ℕ) (X : ι → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (i : ι) (hi : ε ≤ ‖phase (X i)-1‖) :
    test M X ≤ (1 - ε^2/4)^M := by
  classical
  have hn : ‖∏ i, atom (X i) M‖ ≤ ‖atom (X i) M‖ := by
    rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i),norm_mul,norm_prod]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => atom_le _ _))
  refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
  rw [atom_sq]
  have hh : 0 ≤ 1 - ‖phase (X i)-1‖^2/4 := by
    simpa only [atom_sq,pow_one] using sq_nonneg ‖atom (X i) 1‖
  exact pow_le_pow_left₀ hh (by gcongr) _

def dot (n : ι → ℤ) (X : ι → ℝ) := ∑ i, (n i:ℝ)*X i

abbrev Label (ι : Type*) (M : ℕ) := ι → Fin (M+1)

def diff {M : ℕ} (k l : Label ι M) (i : ι) : ℤ := ((k i).val:ℤ)-(l i).val

omit [Fintype ι] in
theorem diff_bound {M : ℕ} (k l : Label ι M) (i : ι) : |diff k l i| ≤ (M:ℤ) := by
  unfold diff
  rw [abs_le]
  have := (k i).isLt
  have := (l i).isLt
  omega

def binomial (M : ℕ) (j : ℕ) : ℝ := M.choose j / (2:ℝ)^M

def weight {M : ℕ} (k : Label ι M) : ℝ := ∏ i, binomial M (k i)

def angle {M : ℕ} (k : Label ι M) (X : ι → ℝ) := ∑ i, ((k i).val:ℝ)*X i

theorem weight_nonneg {M : ℕ} (k : Label ι M) : 0 ≤ weight k :=
  Finset.prod_nonneg fun _ _ => by unfold binomial; positivity

theorem diff_dot {M : ℕ} (k l : Label ι M) (X : ι → ℝ) :
    dot (diff k l) X = angle k X - angle l X := by
  simp only [dot,diff,angle,Int.cast_sub,Int.cast_natCast,sub_mul,Finset.sum_sub_distrib]

theorem atom_expansion (M : ℕ) (x : ℝ) :
    atom x M = ∑ j : Fin (M+1), (binomial M j:ℂ) * phase (j.val*x) := by
  rw [atom,div_pow,add_pow,Finset.sum_div,
    Fin.sum_univ_eq_sum_range (fun j => (binomial M j:ℂ)*phase (j*x))]
  apply Finset.sum_congr rfl
  intro j _
  have hh : phase ((j:ℝ)*x) = phase x^j := by
    rw [phase,phase,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc,Complex.exp_nat_mul]
  rw [hh,binomial]
  push_cast
  ring

variable [DecidableEq ι]

theorem expansion (M : ℕ) (X : ι → ℝ) :
    ∏ i, atom (X i) M = ∑ k : Label ι M, (weight k:ℂ) * phase (angle k X) := by
  simp_rw [atom_expansion]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Finset.prod_mul_distrib,weight,Complex.ofReal_prod,angle,phase,Complex.ofReal_sum,
    Finset.sum_mul,Complex.exp_sum]

theorem total (M : ℕ) :
    ∑ k : Label ι M, weight k = 1 := by
  have hh := expansion M (fun _ : ι => 0)
  simp only [angle,mul_zero,Finset.sum_const_zero,phase_zero,mul_one,atom,
    show (1+1:ℂ) = 2 by norm_num,div_self (by norm_num : (2:ℂ) ≠ 0),one_pow,
    Finset.prod_const_one,←Complex.ofReal_sum] at hh
  exact_mod_cast hh.symm

def count (ι : Type*) [Fintype ι] (M : ℕ) : ℝ := ((M:ℝ)+1)^Fintype.card ι

omit [DecidableEq ι] in
theorem count_ge (ι : Type*) [Fintype ι] (M : ℕ) : 1 ≤ count ι M :=
  one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem diagonal (M : ℕ) : 1/count ι M ≤ ∑ k : Label ι M, weight k ^ 2 := by
  have hc := count_ge ι M
  rw [div_le_iff₀' (by linarith only [hc])]
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Label ι M => (1:ℝ)) weight
  simp only [one_mul,total,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    Label,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_add,Nat.cast_one] at hh
  exact hh

theorem test_expansion (M : ℕ) (X : ι → ℝ) :
    test M X = ∑ k : Label ι M, ∑ l : Label ι M,
      weight k * weight l * Real.cos (dot (diff k l) X) := by
  rw [test,expansion,←Complex.normSq_eq_norm_sq,←Complex.ofReal_re (Complex.normSq _),
    Complex.normSq_eq_conj_mul_self,mul_comm,map_sum,Finset.sum_mul,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_mul,Complex.conj_ofReal,diff_dot,←phase_re,phase_sub,
    ←Complex.re_ofReal_mul,Complex.ofReal_mul]
  congr 1
  ring

end Squeezing.Homogeneous
