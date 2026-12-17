import Kpz.YangianCorrected.RegisterPencil
import Kpz.YangianCorrected.JetInterchange

/-!
# Formal sector multipliers for the ordinary auxiliary interchange

The rational multipliers are indexed by increasing total spin. Reversing
the rapidity changes every multiplier into its reciprocal.
-/

noncomputable section
namespace Kpz.Yangian.Corrected.Fundamental.Braid

open Finset PowerSeries Jet Doublet
variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A] {d : ℝ} {t : ℕ}


lemma times_product (P Q : PowerSeries ℂ) (x y : A) :
    times P x * times Q y = times (P*Q) (x*y) := by
  ext n
  simp only [times,coeff_mul,coeff_mk,smul_mul_assoc,mul_smul_comm,smul_smul,sum_smul]
  exact sum_congr rfl fun i _ => by rw [mul_comm]

lemma times_one (x : A) : times 1 x = C x := by
  ext n
  simp only [times,coeff_mk,coeff_one,coeff_C]
  split <;> simp

lemma times_zero (P : PowerSeries ℂ) : times P (0 : A) = 0 := by
  ext n
  simp [times]

lemma times_add (P Q : PowerSeries ℂ) (x : A) :
    times (P+Q) x = times P x + times Q x := by
  ext n
  simp [times,add_smul]

lemma times_sub (P Q : PowerSeries ℂ) (x : A) :
    times (P-Q) x = times P x - times Q x := by
  ext n
  simp [times,sub_smul]

lemma times_C (z : ℂ) (x : A) : times (C z) x = C (z • x) := by
  ext n
  simp only [times,coeff_mk,coeff_C]
  split <;> simp

lemma times_X (P : PowerSeries ℂ) (x : A) :
    times (X*P) x = X * times P x := by
  ext n
  cases n with
  | zero => simp [times]
  | succ n => simp [times]

lemma step_cancel (hd : 0 < d) (j : ℕ) :
    rationalStep d 1 j * rationalStep d (-1) j = 1 := by
  unfold rationalStep
  let e := X * C (Complex.I * (totalSpin d (j+1) : ℂ))
  have hm : constantCoeff (C (d:ℂ) - e) ≠ 0 := by simp [e,hd.ne']
  have hp : constantCoeff (C (d:ℂ) + e) ≠ 0 := by simp [e,hd.ne']
  simp only [one_mul,neg_mul,map_neg,mul_neg,sub_neg_eq_add,← sub_eq_add_neg]
  change (C (d:ℂ) + e) * (C (d:ℂ) - e)⁻¹ * ((C (d:ℂ) - e) * (C (d:ℂ) + e)⁻¹) = 1
  rw [mul_assoc,← mul_assoc (C (d:ℂ) - e)⁻¹,PowerSeries.inv_mul_cancel _ hm,
    one_mul,PowerSeries.mul_inv_cancel _ hp]

lemma eigenvalue_cancel (hd : 0 < d) (i : ℕ) :
    eigenvalue d 1 i * eigenvalue d (-1) i = 1 := by
  rw [eigenvalue,eigenvalue,← prod_mul_distrib]
  exact prod_eq_one fun _ _ => step_cancel hd _

lemma eigenvalue_initial (hd : 0 < d) (v : ℂ) (i : ℕ) :
    coeff 0 (eigenvalue d v i) = 1 := by
  rw [coeff_zero_eq_constantCoeff,eigenvalue,map_prod]
  refine prod_eq_one fun k _ => ?_
  simp [rationalStep,hd.ne']

structure Resolution (P : Fin (t+1) → A) : Prop where
  complete : ∑ i, P i = 1
  orth : ∀ i j, P i * P j = if i=j then P j else 0

namespace Resolution
variable {P : Fin (t+1) → A} (h : Resolution P)
include h

lemma left (v : ℂ) (i : Fin (t+1)) :
    C (P i) * exchangeSeries P d v = times (eigenvalue d v i) (P i) := by
  rw [exchangeSeries,mul_sum,sum_eq_single_of_mem i (mem_univ _)]
  · rw [← times_one,times_product,one_mul,h.orth,ite_eq_left rfl]
  · intro k _ hk
    rw [← times_one,times_product,h.orth,ite_eq_right hk.symm,times_zero]

lemma right (v : ℂ) (i : Fin (t+1)) :
    exchangeSeries P d v * C (P i) = times (eigenvalue d v i) (P i) := by
  rw [exchangeSeries,sum_mul,sum_eq_single_of_mem i (mem_univ _)]
  · rw [← times_one,times_product,mul_one,h.orth,ite_eq_left rfl]
  · intro k _ hk
    rw [← times_one,times_product,h.orth,ite_eq_right hk,times_zero]

lemma initial (hd : 0 < d) (v : ℂ) :
    coeff 0 (exchangeSeries P d v) = 1 := by
  simp only [exchangeSeries,map_sum,times,coeff_mk,eigenvalue_initial hd,one_smul,h.complete]

lemma inverse (hd : 0 < d) :
    exchangeSeries P d 1 * exchangeSeries P d (-1) = 1 := by
  conv_rhs => rw [← map_one (C (R:=A)),← h.complete,map_sum]
  conv_lhs => rw [← one_mul (exchangeSeries P d 1),← map_one (C (R:=A)),← h.complete,
    map_sum,sum_mul,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [h.left]
  have he := times_product (eigenvalue d 1 i) (eigenvalue d (-1) i) (P i) (P i)
  rw [eigenvalue_cancel hd,h.orth,ite_eq_left rfl,times_one,← h.left (d:=d) (-1),← mul_assoc] at he
  rw [← times_one (P i),times_product,mul_one,h.orth,ite_eq_left rfl,times_one] at he
  exact he
end Resolution

end Kpz.Yangian.Corrected.Fundamental.Braid

