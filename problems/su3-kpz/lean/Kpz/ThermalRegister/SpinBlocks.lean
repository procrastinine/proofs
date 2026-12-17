import Kpz.ThermalRegister.SpinContraction
import Kpz.ThermalRegister.SpectralGate

/-!
# Orthogonal blocks and the spectral gap

A gap for the mixed Casimir bounds every commutator with a spectral
projection. Summing the squared bounds over the projections costs
a factor of two, independently of their number.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}

namespace Casimir

variable {e : Fin (Sec.k+1) → ℝ} {R : Gate α d}
  {J : Fin N → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} {c : ℝ}

variable {β I : Type} [Fintype β] [DecidableEq β] [Fintype I]
  {B : Rep S.𝔤 β} (P : PairSpectrum A B I)

lemma sum_left (Y : PairM α β) :
    ∑ i, hn (P.P i * Y)^2 = hn Y^2 := by
  have h (j : I) : hn (P.P j * Y)^2 = ip Y (P.P j * Y) := by
    rw [← ip_self,ip_left,P.herm,← Matrix.mul_assoc,P.idem]
  simp_rw [h]
  rw [← ip_sum',← Finset.sum_mul,P.complete,Matrix.one_mul,ip_self]

lemma sum_right (Y : PairM α β) :
    ∑ i, hn (Y * P.P i)^2 = hn Y^2 := by
  have h (j : I) : hn (Y * P.P j)^2 = ip Y (Y * P.P j) := by
    rw [← ip_self,ip_right,P.herm,Matrix.mul_assoc,P.idem]
  simp_rw [h]
  rw [← ip_sum',← Finset.mul_sum,P.complete,Matrix.mul_one,ip_self]

lemma sum_blocks (Y : PairM α β) :
    ∑ i, ∑ j, hn (P.P i * Y * P.P j)^2 = hn Y^2 := by
  simp_rw [sum_right,sum_left]

lemma right_le (Y : PairM α β) (j : I) : hn (Y * P.P j)^2 ≤ hn Y^2 := by
  exact (single_le_sum (f:=fun i => hn (Y * P.P i)^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)).trans_eq (sum_right P Y)

lemma left_le (Y : PairM α β) (j : I) : hn (P.P j * Y)^2 ≤ hn Y^2 := by
  exact (single_le_sum (f:=fun i => hn (P.P i * Y)^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)).trans_eq (sum_left P Y)

lemma x_block (Y : PairM α β) (i j : I) :
    P.P i * adM (pairX A B) Y * P.P j =
      ((P.x i-P.x j:ℝ):ℂ) • (P.P i * Y * P.P j) := by
  rw [ad_apply,mul_sub,sub_mul,← Matrix.mul_assoc,P.eig_left,
    Matrix.mul_assoc _ (Y * _),
    Matrix.mul_assoc Y,P.eig,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
    mul_smul_comm,Complex.ofReal_sub,sub_smul,Matrix.mul_assoc]

lemma x_energy (Y : PairM α β) :
    hn (adM (pairX A B) Y)^2 =
      ∑ i, ∑ j, (P.x i-P.x j)^2 * hn (P.P i * Y * P.P j)^2 := by
  rw [← sum_blocks P]
  simp only [x_block, hn_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

lemma op_block (z : I → ℂ) (Y : PairM α β) (i j : I) :
    P.P i * adM (P.op z) Y * P.P j =
      (z i-z j) • (P.P i * Y * P.P j) := by
  rw [ad_apply,mul_sub,sub_mul,← Matrix.mul_assoc,P.op_left,
    Matrix.mul_assoc _ (Y * _),
    Matrix.mul_assoc Y,P.op_right,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
    mul_smul_comm,sub_smul,Matrix.mul_assoc]

lemma op_energy (z : I → ℂ) (Y : PairM α β) :
    hn (adM (P.op z) Y)^2 =
      ∑ i, ∑ j, ‖z i-z j‖^2 * hn (P.P i * Y * P.P j)^2 := by
  rw [← sum_blocks P]
  simp only [op_block, hn_smul, mul_pow]

theorem op_gap {s : ℝ} (hs : 0 ≤ s) (hg : ∀ ⦃i j⦄, i ≠ j → s ≤ |P.x i-P.x j|)
    {z : I → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1) (Y : PairM α β) :
    s^2 * hn (adM (P.op z) Y)^2 ≤ 4 * hn (adM (pairX A B) Y)^2 := by
  rw [op_energy, x_energy P]
  simp only [Finset.mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [← mul_assoc,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  by_cases h : i = j
  · simp [h]
  have hh : ‖z i-z j‖ ≤ 2 := (norm_sub_le _ _).trans
    ((add_le_add (hz i) (hz j)).trans_eq (by norm_num))
  rw [mul_comm]
  exact mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq (by norm_num))
    ((pow_le_pow_left₀ hs (hg h) 2).trans_eq (sq_abs _)) (sq_nonneg _) (by norm_num)

theorem projection_gap {s : ℝ} (hs : 0 ≤ s)
    (hg : ∀ ⦃i j⦄, i ≠ j → s ≤ |P.x i-P.x j|) (Y : PairM α β) :
    s^2 * (∑ k, hn (adM (P.P k) Y)^2) ≤ 2 * hn (adM (pairX A B) Y)^2 := by
  classical
  let w (k : I) (j : I) : ℂ := if j = k then 1 else 0
  have hw (k : I) : P.op (w k) = P.P k := by
    simp only [PairSpectrum.op,w,ite_smul,one_smul,zero_smul,sum_ite_eq',mem_univ,ite_true]
  have he (i j : I) : s^2 * (∑ k, ‖w k i-w k j‖^2) ≤ 2 * (P.x i-P.x j)^2 := by
    by_cases h : i = j
    · simp [h]
    have ht (k : I) : ‖w k i-w k j‖^2 =
        (if i = k then (1:ℝ) else 0) + (if j = k then (1:ℝ) else 0) := by
      by_cases hi : i = k
      · subst k
        simp [w,Ne.symm h]
      by_cases hj : j = k
      · subst k
        simp [w,h]
      simp [w,hi,hj]
    simp_rw [ht]
    rw [sum_add_distrib,sum_ite_eq,sum_ite_eq,ite_eq_left (mem_univ _),ite_eq_left (mem_univ _),
      one_add_one_eq_two,mul_comm]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hs (hg h) 2).trans_eq (sq_abs _))
      (by norm_num)
  conv_lhs =>
    arg 2; arg 2; ext k; rw [← hw k,op_energy]
  rw [x_energy P,sum_comm]
  simp only [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  simp only [← Finset.sum_mul,← Finset.mul_sum]
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (he i j) (sq_nonneg _)

end Casimir

end Kpz.ThermalRegister
