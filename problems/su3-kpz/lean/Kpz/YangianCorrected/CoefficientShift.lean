import Kpz.YangianCorrected.Adjugate
import Mathlib.Data.Nat.Choose.Basic

/-!
# Translation of a Laurent expansion

If the inverse spectral parameter is the series variable, translating
the parameter by minus z amounts to substituting x/(1-zx). We use its
finite triangular coefficient formula, including when the coefficients
belong to a noncommutative algebra.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Fundamental

open Axis Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type*} [Ring A]

open Finset
variable [Algebra ℂ A] {B : Type*} [Ring B] [Algebra ℂ B]

def lag (M : ℕ → A) : ℕ → A
  | 0 => 0
  | n+1 => M n

def shift (z : ℂ) (M : ℕ → A) : ℕ → A
  | 0 => M 0
  | n+1 => ∑ k ∈ range (n+1), ((n.choose k:ℂ)*z^(n-k)) • M (k+1)

theorem shift_lag (z : ℂ) (M : ℕ → A) (n : ℕ) :
    shift z (lag M) (n+1) = shift z M n + z • shift z (lag M) n := by
  cases n with
  | zero => simp [shift,lag]
  | succ n =>
    have h (k : ℕ) (hk : k ≤ n) : (((n+1).choose k:ℂ)*z^(n+1-k)) =
        ((n.choose k:ℂ)*z^(n-k))*z +
          (if k=0 then 0 else (n.choose (k-1):ℂ)*z^(n+1-k)) := by
      cases k with
      | zero => simp [pow_succ]
      | succ k =>
        simp only [Nat.choose_succ_succ,Nat.cast_add,Nat.succ_ne_zero,↓reduceIte,
          Nat.succ_sub_one,add_mul]
        rw [show n+1-(k+1) = n-(k+1)+1 by omega,pow_succ]
        ring
    simp only [shift,lag,smul_sum,smul_smul]
    rw [sum_range_succ]
    have hh : ∑ k ∈ range (n+1), (((n+1).choose k:ℂ)*z^(n+1-k)) • M k =
        (∑ k ∈ range (n+1), (z*((n.choose k:ℂ)*z^(n-k))) • M k) +
        ∑ k ∈ range n, ((n.choose k:ℂ)*z^(n-k)) • M (k+1) := by
      rw [sum_congr (s₂:=range (n+1)) (g:=fun k => (z*((n.choose k:ℂ)*z^(n-k))) • M k +
        (if k=0 then (0:ℂ) else (n.choose (k-1):ℂ)*z^(n+1-k)) • M k)
        rfl (fun k hk => by rw [h k (by simpa using hk),add_smul,mul_comm _ z]),
        sum_add_distrib]
      congr 1
      rw [sum_range_succ']
      simp
    rw [hh,sum_range_succ (n:=n) (f:=fun k => ((n.choose k:ℂ)*z^(n-k)) • M (k+1))]
    simp only [Nat.choose_self,Nat.sub_self,pow_zero,Nat.cast_one,one_mul,one_smul]
    abel

theorem shift_map (z : ℂ) (M : ℕ → A) (L : A →ₗ[ℂ] B) (n : ℕ) :
    shift z (fun k => L (M k)) n = L (shift z M n) := by
  cases n <;> simp [shift,map_sum]

theorem shift_add (z : ℂ) (M N : ℕ → A) (n : ℕ) :
    shift z (fun k => M k + N k) n = shift z M n + shift z N n := by
  cases n <;> simp [shift,smul_add,sum_add_distrib]

theorem shift_change (z : ℂ) {M N : ℕ → A} {n : ℕ} (h : ∀ i < n, M i = N i) :
    shift z M n - shift z N n = M n - N n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [shift,shift,sum_range_succ,sum_range_succ]
    simp only [Nat.choose_self,Nat.sub_self,pow_zero,Nat.cast_one,one_mul,one_smul]
    rw [sum_congr (s₂:=range n) (g:=fun k => ((n.choose k:ℂ)*z^(n-k)) • N (k+1))
      rfl (fun i hi => by rw [h _ (by simpa using hi)])]
    rw [add_sub_add_left_eq_sub]

theorem shift_vanish (z : ℂ) {M : ℕ → A} {n : ℕ} (h : ∀ i < n, M i = 0) :
    shift z M n = M n := by
  have ht := shift_change (N:=fun _ => 0) z h
  have hz : shift z (fun _ => (0:A)) n = 0 := by cases n <;> simp [shift]
  simpa only [hz,sub_zero] using ht

theorem shift_pair (z : ℂ) (M : ℕ → A) (U V : A) (n : ℕ) :
    shift z (fun k => U * M k - M k * V) n = U * shift z M n - shift z M n * V := by
  cases n <;> simp only [shift,smul_sub,sum_sub_distrib,mul_sum,sum_mul,mul_smul_comm,smul_mul_assoc]

theorem shift_invariant {M : ℕ → Block A} {q : Triple A} {n : ℕ}
    (hi : ∀ k ≤ n, Invariant q (M k)) (z : ℂ) : Invariant q (shift z M n) := by
  intro i
  rw [Ring.lie_def,← shift_pair]
  exact (shift_vanish z (fun k hk => hi k hk.le i)).trans (hi n le_rfl i)

def defect (q j : Triple A) (M : ℕ → Block A) (i : Axis) (n : ℕ) :=
  error q j (M n) (lag M n) i

def dual (M : ℕ → Block A) (n : ℕ) := sharp (shift (-2) M n)

def reversed (q j : Triple A) (M : ℕ → Block A) (i : Axis) (n : ℕ) :=
  ⁅T (A:=A) i,M n⁆ + (minus q j i * lag M n - lag M n * plus q j i)

theorem shift_defect (q j : Triple A) (M : ℕ → Block A) (i : Axis) (z : ℂ) (n : ℕ) :
    shift z (defect q j M i) n =
      ⁅T (A:=A) i,shift z M n⁆ + (plus q j i * shift z (lag M) n -
        shift z (lag M) n * minus q j i) := by
  unfold defect error solved applyPair
  simp only [Pi.add_apply,shift_add,shift_pair,Ring.lie_def]

theorem reverse_defect {q j : Triple A} {M : ℕ → Block A} {i : Axis} {n : ℕ}
    (hi : ∀ k < n, Invariant q (M k)) (he : ∀ k < n, defect q j M i k = 0) :
    reversed q j (dual M) i n = sharp (defect q j M i n) := by
  cases n with
  | zero => simp [reversed,defect,dual,lag,shift,error,solved,applyPair,← Ring.lie_def,sharp_lie]
  | succ n =>
    have hc : shift (-2) (defect q j M i) n = 0 :=
      (shift_vanish _ (fun k hk => he k (Nat.lt_succ_of_lt hk))).trans (he n (by omega))
    have hr : shift (-2) (defect q j M i) (n+1) = defect q j M i (n+1) :=
      shift_vanish _ he
    rw [shift_defect] at hc hr
    have hh (X : Block A) : (-2:ℂ) • X = -(2 * X) := by rw [neg_smul,two_smul,two_mul]
    have hx : ⁅T (A:=A) i,shift (-2) M (n+1)⁆ + (plus q j i * shift (-2) M n -
        shift (-2) M n * minus q j i) + 2 * ⁅T (A:=A) i,shift (-2) M n⁆ =
          defect q j M i (n+1) := by
      rw [shift_lag,hh] at hr
      linear_combination (norm := noncomm_ring) hr + 2 * hc
    rw [reversed,lag,dual,dual,← hx,two_mul _,sharp_add,sharp_add,sharp_add,
      sharp_lie,sharp_lie,← two_mul,add_assoc,sharp_opposite
        (shift_invariant (M:=M) (fun k hk => hi k (by omega)) _)]

end Fundamental
end Kpz.Yangian.Corrected
