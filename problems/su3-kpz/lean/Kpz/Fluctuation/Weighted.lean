import Kpz.Fluctuation.PrefixMoment

/-!
# Approximating the geometric weights on a short interval

Distinct sites give orthogonal vectors at the product trace. The
error of replacing the weights with their value at the last site
is therefore of order the three-halves power of the rescaled length.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

variable {m : ℕ} {q : Mat (Fin d)} {z : ℂ}

lemma ms_sites (f : Fin m → Fin n) (hf : Function.Injective f) (u : Fin m → ℂ)
    (hq : ntr q = 0) :
    ms (∑ i, u i • loc (f i) q) = ∑ i, ‖u i‖^2 * ms q := by
  simp only [ms,conjTranspose_sum,Finset.sum_mul,Finset.mul_sum,ntr_sum,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · change ms (u i • loc (f i) q) = _
    rw [ms_scale,ms_loc,ms]
  · intro j _ hj
    rw [conjTranspose_smul,conjTranspose_loc,Matrix.smul_mul,Matrix.mul_smul,ntr_smul,
      ntr_smul,ntr_at (comm_loc_of_ne (hf.ne hj) qᴴ),hq,mul_zero,mul_zero,mul_zero,Complex.zero_re]
  simp

def siteIn (h : k+m ≤ n) (i : Fin m) := Fin.castLE h (Fin.natAdd k i)

def part (h : k+m ≤ n) (z : ℂ) (q : Mat (Fin d)) :=
  ∑ i : Fin m, (z * relax z^(m-1-i.val)) • loc (siteIn h i) q

def flat (h : k+m ≤ n) (z : ℂ) (q : Mat (Fin d)) :=
  ∑ i : Fin m, z • loc (siteIn h i) q

omit [NeZero d] in
lemma flat_eq (h : k+m ≤ n) (z : ℂ) (q : Mat (Fin d)) :
    flat h z q = z • (spinSum h q - spinSum ((Nat.le_add_right _ _).trans h) q) := by
  rw [flat,← Finset.smul_sum,spinSum,Fin.sum_univ_add,spinSum]
  erw [add_sub_cancel_left]
  rfl

lemma relax_le (hz : ‖z‖^2 ≤ 1) (n : ℕ) : ‖relax z^n‖ ≤ 1 := by
  rw [norm_pow,relax,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hz)]
  exact pow_le_one₀ (sub_nonneg.mpr hz) (sub_le_self _ (sq_nonneg _))

lemma relax_diff (hz : ‖z‖^2 ≤ 1) (n : ℕ) :
    ‖relax z^n-1‖ ≤ n * ‖z‖^2 := by
  have h : (1-‖z‖^2)^n ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hz) (sub_le_self _ (sq_nonneg _))
  rw [relax,← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr h)]
  have he := one_add_mul_le_pow (show -2 ≤ -(‖z‖^2) by linarith) n
  rw [← sub_eq_add_neg] at he
  linarith

lemma part_bound (h : k+m ≤ n) (hz : ‖z‖^2 ≤ 1) (hq : ntr q = 0) :
    nrmA (part h z q - flat h z q) ≤
      (m * ‖z‖^2) * Real.sqrt (m * ‖z‖^2 * ms q) := by
  have hm := ms_nonneg q
  have hf : Function.Injective (siteIn h) := by
    intro i j he
    exact Fin.ext (Nat.add_left_cancel (show k+i.val=k+j.val from congrArg Fin.val he))
  apply le_of_sq_le_sq _ (by positivity)
  rw [← ms_nrmA,part,flat,← sum_sub_distrib]
  simp only [← sub_smul]
  rw [ms_sites _ hf _ hq,mul_pow,Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _i : Fin m, (‖z‖*(m*‖z‖^2))^2 * ms q := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) ?_ _) hm
      rw [← mul_sub_one,norm_mul]
      exact mul_le_mul_of_nonneg_left ((relax_diff hz _).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : m-1-i.val ≤ m)) (sq_nonneg _)))
        (norm_nonneg _)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

omit [NeZero d] in
lemma part_add {l : ℕ} (h : k+(m+l) ≤ n) (z : ℂ) (q : Mat (Fin d)) :
    part h z q = relax z^l • part (show k+m ≤ n by omega) z q +
      part (show (k+m)+l ≤ n by omega) z q := by
  rw [part,Fin.sum_univ_add,part,part,Finset.smul_sum]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [Fin.val_castAdd,show m+l-1-i.val=l+(m-1-i.val) by omega,
      pow_add,smul_smul,mul_left_comm]
    rfl
  refine sum_congr rfl fun i _ => ?_
  have he : siteIn h (Fin.natAdd m i) = siteIn (show (k+m)+l ≤ n by omega) i := by
    apply Fin.ext
    change k+(m+i.val)=(k+m)+i.val
    omega
  rw [he,Fin.val_natAdd,show m+l-1-(m+i.val)=l-1-i.val by omega]


end Kpz.Fluctuation
