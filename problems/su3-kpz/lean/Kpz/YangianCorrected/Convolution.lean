import Kpz.YangianCorrected.FundamentalSeries
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Series identities over a noncommutative algebra

Products of coefficients can be manipulated either as finite sums
or as coefficients of products of formal power series. A series with
unit constant term has the same inverse on both sides.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Fundamental

open Axis Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type*} [Ring A]

open Finset PowerSeries
variable {M N P : ℕ → A}

theorem coefficient_product (M N : ℕ → A) (n : ℕ) :
    coeff n (PowerSeries.mk M * PowerSeries.mk N) = convolution M N n := by
  rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_mk,convolution]

theorem convolution_mk (M N : ℕ → A) :
    PowerSeries.mk (convolution M N) = PowerSeries.mk M * PowerSeries.mk N := by
  ext n
  rw [coeff_mk,coefficient_product]

theorem delta_mk : PowerSeries.mk (delta A) = 1 := by
  ext n
  rw [coeff_mk,coeff_one]
  cases n <;> simp [delta]

theorem series_ext (h : PowerSeries.mk M = PowerSeries.mk N) : M = N := by
  funext i
  simpa only [coeff_mk] using congrArg (coeff i) h

theorem convolution_assoc (M N P : ℕ → A) :
    convolution (convolution M N) P = convolution M (convolution N P) := by
  apply series_ext
  simp only [convolution_mk,mul_assoc]

theorem convolution_left (M : ℕ → A) : convolution (delta A) M = M := by
  apply series_ext
  rw [convolution_mk,delta_mk,one_mul]

theorem convolution_right (M : ℕ → A) : convolution M (delta A) = M := by
  apply series_ext
  rw [convolution_mk,delta_mk,mul_one]

theorem convolution_left_cancel (h0 : M 0 = 1) (h : convolution M N = convolution M P) :
    N = P := by
  funext i
  induction i using Nat.strong_induction_on with | ind i ih =>
  have he := convolution_diff (M:=M) (M':=M) (fun _ _ => rfl) ih
  rw [h,sub_self,sub_self,zero_mul,zero_add,h0,one_mul] at he
  exact sub_eq_zero.mp he.symm

theorem convolution_inverse (h0 : M 0 = 1) (h : convolution M N = delta A) :
    convolution N M = delta A := by
  apply convolution_left_cancel h0
  rw [← convolution_assoc,h,convolution_left,convolution_right]

theorem convolution_const (x : A) (M N : ℕ → A) :
    convolution (fun k => x * M k) N = fun k => x * convolution M N k := by
  funext n
  simp only [convolution,mul_assoc,mul_sum]

theorem convolution_tail (M N : ℕ → A) :
    convolution M N = fun n => M 0 * N n + lag (convolution (fun k => M (k+1)) N) n := by
  funext n
  cases n with
  | zero => simp [convolution,lag]
  | succ n =>
    simp only [lag,convolution,sum_range_succ' (n:=n+1),Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
    rw [add_comm]

variable [Algebra ℂ A]

theorem shift_constant (z : ℂ) (x : A) (M : ℕ → A) (n : ℕ) :
    shift z (fun k => x * M k) n = x * shift z M n := by
  cases n <;> simp only [shift,mul_sum,mul_smul_comm]

theorem shift_smul (z a : ℂ) (M : ℕ → A) (n : ℕ) :
    shift z (fun k => a • M k) n = a • shift z M n := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [shift,smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm ..

theorem shift_head (z : ℂ) (M : ℕ → A) (n : ℕ) :
    shift z M (n+1) = shift z (lag (fun k => M (k+1))) (n+1) := by
  simp only [shift,lag]

theorem shift_lag_product (z : ℂ) (M N : ℕ → A) (n : ℕ) :
    convolution (shift z (lag M)) N (n+1) =
      convolution (shift z M) N n + z • convolution (shift z (lag M)) N n := by
  rw [convolution,sum_range_succ']
  simp only [shift_lag,show shift z (lag M) 0 = 0 from rfl,zero_mul,add_zero,add_mul,smul_mul_assoc,
    Nat.succ_sub_succ_eq_sub,sum_add_distrib,← smul_sum,convolution]

theorem shift_product (z : ℂ) (M N : ℕ → A) (n : ℕ) :
    shift z (convolution M N) n = convolution (shift z M) (shift z N) n := by
  induction n generalizing M with
  | zero => simp [convolution,shift]
  | succ n ih =>
    let L := fun k => M (k+1)
    have ht : lag (convolution L N) = convolution (lag L) N := by
      funext i
      cases i with
      | zero => simp [lag,convolution]
      | succ i => rw [lag,convolution_lag_left]
    have hu : shift z M = fun k => delta A k * M 0 + shift z (lag L) k := by
      funext i
      cases i with
      | zero => simp [delta,lag,shift]
      | succ i => simpa only [delta,zero_mul,zero_add] using shift_head z M i
    have hv (k) : delta A k * M 0 = M 0 * delta A k := by cases k <;> simp [delta]
    rw [convolution_tail M N,shift_add,shift_constant,shift_lag]
    change _ + (shift z (convolution L N) n + z • shift z (lag (convolution L N)) n) = _
    rw [ht,ih,ih]
    conv_rhs =>
      rw [hu]
      simp only [hv]
      rw [convolution_add_left,convolution_const,convolution_left,shift_lag_product]

theorem shift_head_replace (z : ℂ) (n : ℕ) {M N : ℕ → A}
    (he : ∀ k, M (k+1) = N (k+1)) : shift z M (n+1) = shift z N (n+1) := by
  simp only [shift,he]

theorem shift_twice_lag (z w : ℂ) (M : ℕ → A) (n : ℕ) :
    shift z (shift w (lag M)) (n+1) =
      shift z (shift w M) n + (z+w) • shift z (shift w (lag M)) n := by
  have hh : shift w (lag M) = lag (fun k => shift w M k + w • shift w (lag M) k) := by
    funext k
    cases k with
    | zero => rfl
    | succ k => exact shift_lag ..
  conv_lhs => rw [hh,shift_lag,shift_add,shift_smul,← hh]
  rw [add_smul]
  abel

theorem shift_twice (z w : ℂ) (M : ℕ → A) (n : ℕ) :
    shift z (shift w M) n = shift (z+w) M n := by
  induction n generalizing M with
  | zero => rfl
  | succ n ih =>
    let L := fun k => M (k+1)
    rw [shift_head_replace z n (N:=shift w (lag L)) (shift_head w M),
      shift_twice_lag,ih,ih,← shift_lag,← shift_head]

theorem shift_zero (M : ℕ → A) (n : ℕ) : shift 0 M n = M n := by
  induction n generalizing M with
  | zero => rfl
  | succ n ih => rw [shift_head,shift_lag,ih,zero_smul,add_zero]

def dilate (z : ℂ) (M : ℕ → A) (n : ℕ) := z^n • M n

theorem dilate_product (z : ℂ) (M N : ℕ → A) (n : ℕ) :
    dilate z (convolution M N) n = convolution (dilate z M) (dilate z N) n := by
  rw [dilate,convolution,convolution,smul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [dilate,dilate,smul_mul_assoc,mul_smul_comm,smul_smul,← pow_add,
    Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))]

theorem dilate_shift (z w : ℂ) (M : ℕ → A) (n : ℕ) :
    dilate z (shift w M) n = shift (z*w) (dilate z M) n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [dilate,shift,shift,smul_sum]
    refine sum_congr rfl fun k hk => ?_
    have h : n-k+(k+1)=n+1 := by simp only [mem_range] at hk; omega
    rw [dilate,smul_smul,smul_smul,mul_pow]
    congr 1
    conv_lhs => lhs; rw [← h,pow_add]
    ring

theorem dilate_dilate (z w : ℂ) (M : ℕ → A) (n : ℕ) :
    dilate z (dilate w M) n = dilate (z*w) M n := by simp [dilate,smul_smul,mul_pow]

theorem dilate_delta (z : ℂ) : dilate z (delta A) = delta A := by
  funext i
  cases i <;> simp [dilate,delta]

end Fundamental
end Kpz.Yangian.Corrected
