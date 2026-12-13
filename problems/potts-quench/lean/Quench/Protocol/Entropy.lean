module

public import Quench.Protocol.Pressure
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Finite-dimensional relative entropy

A state is given in an orthonormal eigenbasis. Its relative entropy
is a finite sum over the two spectra. The support condition allows
zero weights in both spectra, and the scalar logarithm inequality
gives nonnegativity without any matrix logarithm convention at zero.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped InnerProductSpace

structure State (J H : Type*) [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  basis : OrthonormalBasis J ℂ H
  weight : J → ℝ
  nonnegative : ∀ j, 0 ≤ weight j
  mass : ∑ j, weight j = 1

namespace State

variable {J H : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ σ : State J H)

def diagonal (x : H) := ∑ j, ρ.weight j * ‖⟪x,ρ.basis j⟫_ℂ‖^2

def transition (j k : J) := ‖⟪σ.basis k,ρ.basis j⟫_ℂ‖^2

def logMean := ∑ k, ρ.diagonal (σ.basis k) * Real.log (σ.weight k)

def relative := ρ.logMean ρ - ρ.logMean σ

def Faithful := ∀ j, 0 < ρ.weight j

def Supported := ∀ j k, 0 < ρ.weight j → σ.weight k = 0 → ρ.transition σ j k = 0

def Dominates (p : ℝ) := ∀ x, p * σ.diagonal x ≤ ρ.diagonal x

theorem diagonal_nonneg (x : H) : 0 ≤ ρ.diagonal x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (ρ.nonnegative _) (sq_nonneg _)

theorem diagonal_eigen (j : J) : ρ.diagonal (ρ.basis j) = ρ.weight j := by
  classical
  rw [diagonal,Fintype.sum_eq_single j]
  · simp
  intro k hk
  simp [ρ.basis.inner_eq_ite,Ne.symm hk]

theorem weight_component (x : H) (j : J) :
    ρ.weight j * ‖⟪x,ρ.basis j⟫_ℂ‖^2 ≤ ρ.diagonal x :=
  Finset.single_le_sum (f := fun k => ρ.weight k * ‖⟪x,ρ.basis k⟫_ℂ‖^2)
    (fun k _ => mul_nonneg (ρ.nonnegative k) (sq_nonneg _)) (Finset.mem_univ j)

theorem transition_nonnegative (j k : J) : 0 ≤ ρ.transition σ j k := sq_nonneg _

theorem row_sum (j : J) : ∑ k, ρ.transition σ j k = 1 := by
  rw [show (∑ k, ρ.transition σ j k) = ‖ρ.basis j‖^2 from σ.basis.sum_sq_norm_inner_right _,
    ρ.basis.norm_eq_one,one_pow]

theorem column_sum (k : J) : ∑ j, ρ.transition σ j k = 1 := by
  rw [show (∑ j, ρ.transition σ j k) = ‖σ.basis k‖^2 from ρ.basis.sum_sq_norm_inner_left _,
    σ.basis.norm_eq_one,one_pow]

theorem logMean_expand :
    ρ.logMean σ = ∑ j, ∑ k, ρ.weight j * ρ.transition σ j k * Real.log (σ.weight k) := by
  simp only [logMean,diagonal,transition,Finset.sum_mul]
  exact Finset.sum_comm

theorem relative_expand :
    ρ.relative σ = ∑ j, ∑ k, ρ.weight j * ρ.transition σ j k *
      (Real.log (ρ.weight j) - Real.log (σ.weight k)) := by
  rw [relative,ρ.logMean_expand σ]
  simp only [mul_sub,Finset.sum_sub_distrib]
  rw [logMean]
  refine congrArg (· - _) (Finset.sum_congr rfl fun j _ => ?_)
  rw [← Finset.sum_mul,← Finset.mul_sum,ρ.row_sum,ρ.diagonal_eigen,mul_one]

theorem total_change :
    (∑ j, ∑ k, ρ.transition σ j k * (ρ.weight j - σ.weight k)) = 0 := by
  simp only [mul_sub,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun j k => ρ.transition σ j k * σ.weight k)]
  simp only [← Finset.sum_mul,ρ.row_sum σ,ρ.column_sum σ,one_mul,ρ.mass,σ.mass,sub_self]

variable {ρ σ}

theorem Faithful.supported (h : σ.Faithful) (ρ : State J H) : ρ.Supported σ :=
  fun _ k _ hk => ((h k).ne' hk).elim

theorem Dominates.supported {p : ℝ} (h : σ.Dominates ρ p) (hp : 0 < p) : ρ.Supported σ := by
  intro j k hj hk
  have ht := (mul_le_mul_of_nonneg_left (ρ.weight_component (σ.basis k) j) hp.le).trans
    (h (σ.basis k))
  rw [σ.diagonal_eigen,hk,← mul_assoc] at ht
  exact le_antisymm (nonpos_of_mul_nonpos_right ht (mul_pos hp hj)) (sq_nonneg _)

theorem Supported.relative_nonneg (h : ρ.Supported σ) : 0 ≤ ρ.relative σ := by
  rw [ρ.relative_expand,← ρ.total_change σ]
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro k _
  have ht := ρ.transition_nonnegative σ j k
  rcases (ρ.nonnegative j).eq_or_lt with hj|hj
  · rw [← hj,zero_mul,zero_mul,zero_sub]
    exact mul_nonpos_of_nonneg_of_nonpos ht (neg_nonpos.mpr (σ.nonnegative k))
  rcases (σ.nonnegative k).eq_or_lt with hk|hk
  · rw [h j k hj hk.symm,zero_mul,mul_zero,zero_mul]
  have hl := Real.log_le_sub_one_of_pos (div_pos hk hj)
  rw [Real.log_div hk.ne' hj.ne'] at hl
  have hh := mul_le_mul_of_nonneg_right hl hj.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hj.ne',one_mul] at hh
  rw [mul_comm (ρ.weight j),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith) ht

end State

end Quench.Protocol
end
