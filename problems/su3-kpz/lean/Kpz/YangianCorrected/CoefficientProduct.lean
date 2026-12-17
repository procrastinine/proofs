import Kpz.YangianCorrected.CoefficientShift

/-!
# Multiplication of coefficient equations

For a product of two intertwiners, the two terms involving the action
on the intermediate space cancel. Below we apply this cancellation to
an intertwiner and its shifted adjugate.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Fundamental

open Axis Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type*} [Ring A]

open Finset

def convolution (M N : ℕ → A) (n : ℕ) := ∑ i ∈ range (n+1), M i * N (n-i)

theorem convolution_add_left (M N P : ℕ → A) (n : ℕ) :
    convolution (fun k => M k + N k) P n = convolution M P n + convolution N P n := by
  simp only [convolution,add_mul,sum_add_distrib]

theorem convolution_add_right (M N P : ℕ → A) (n : ℕ) :
    convolution M (fun k => N k + P k) n = convolution M N n + convolution M P n := by
  simp only [convolution,mul_add,sum_add_distrib]

theorem convolution_lag_left (M N : ℕ → A) (n : ℕ) :
    convolution (lag M) N (n+1) = convolution M N n := by
  rw [convolution,sum_range_succ']
  simp only [lag,Nat.succ_sub_succ_eq_sub,zero_mul,add_zero,convolution]

theorem convolution_lag_right (M N : ℕ → A) (n : ℕ) :
    convolution M (lag N) (n+1) = convolution M N n := by
  rw [convolution,sum_range_succ,Nat.sub_self,lag,mul_zero,add_zero,convolution]
  refine sum_congr rfl fun i hi => ?_
  rw [show n+1-i = n-i+1 by simp only [mem_range] at hi; omega,lag]

theorem convolution_top_left {M : ℕ → A} (N : ℕ → A) {n : ℕ} (h : ∀ i < n, M i = 0) :
    convolution M N n = M n * N 0 := by
  rw [convolution,sum_range_succ,sum_eq_zero (fun i hi => by
    rw [h _ (mem_range.mp hi),zero_mul]),zero_add,Nat.sub_self]

theorem convolution_top_right (M : ℕ → A) {N : ℕ → A} {n : ℕ} (h : ∀ i < n, N i = 0) :
    convolution M N n = M 0 * N n := by
  rw [convolution,sum_range_succ',sum_eq_zero (fun i hi => by
    rw [h _ (by simp only [mem_range] at hi; omega),mul_zero]),zero_add,Nat.sub_zero]

theorem convolution_diff {M N M' N' : ℕ → A} {n : ℕ} (hm : ∀ i < n, M i = M' i)
    (hn : ∀ i < n, N i = N' i) :
    convolution M N n - convolution M' N' n =
      (M n - M' n) * N 0 + M' 0 * (N n - N' n) := by
  rw [← convolution_top_left (M:=fun k => M k - M' k) N (fun k hk => sub_eq_zero.mpr (hm k hk)),
    ← convolution_top_right (N:=fun k => N k - N' k) M' (fun k hk => sub_eq_zero.mpr (hn k hk))]
  simp only [convolution,mul_sub,sub_mul,sum_sub_distrib]
  abel

theorem convolution_pair (U V W : A) (M N : ℕ → A) (n : ℕ) :
    convolution (fun k => U*M k-M k*V) N n + convolution M (fun k => V*N k-N k*W) n =
      U * convolution M N n - convolution M N n * W := by
  simp only [convolution,← sum_add_distrib,mul_sum,sum_mul,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by noncomm_ring

theorem convolution_chain (D U V W : A) (M N : ℕ → A) (n : ℕ) :
    convolution (fun k => ⁅D,M k⁆ + (U*lag M k-lag M k*V)) N (n+1) +
      convolution M (fun k => ⁅D,N k⁆ + (V*lag N k-lag N k*W)) (n+1) =
        ⁅D,convolution M N (n+1)⁆ + (U*convolution M N n-convolution M N n*W) := by
  have aux (U V : A) (M : ℕ → A) :
      (fun k => U*lag M k-lag M k*V) = lag (fun k => U*M k-M k*V) := by
    funext k
    cases k <;> simp [lag]
  simp only [Ring.lie_def]
  rw [convolution_add_left,convolution_add_right,add_add_add_comm,aux,aux,convolution_lag_left,
    convolution_lag_right,convolution_pair,convolution_pair]

variable [Algebra ℂ A] {q j : Triple A} {M : ℕ → Block A}

def determinant (M : ℕ → Block A) := convolution M (dual M)

theorem determinant_chain (h0 : M 0 = 1) {n : ℕ}
    (hi : ∀ k ≤ n, Invariant q (M k)) {i : Axis} (he : ∀ k ≤ n, defect q j M i k = 0) :
    ⁅T (A:=A) i,determinant M (n+1)⁆ + ⁅plus q j i,determinant M n⁆ =
      scalar (tr (defect q j M i (n+1))) := by
  have hz : dual M 0 = 1 := by rw [dual,shift,h0,sharp_one]
  have hr (k) (hk : k ≤ n+1) : reversed q j (dual M) i k = sharp (defect q j M i k) :=
    reverse_defect (fun l hl => hi l (by omega)) (fun l hl => he l (by omega))
  have hg : convolution (defect q j M i) (dual M) (n+1) +
      convolution M (reversed q j (dual M) i) (n+1) =
      ⁅T (A:=A) i,determinant M (n+1)⁆ + ⁅plus q j i,determinant M n⁆ :=
    convolution_chain (T i) (plus q j i) (minus q j i) (plus q j i) _ _ n
  rw [← hg,convolution_top_left _ (fun k hk => he k (by omega)),
    convolution_top_right _ (fun k hk => by rw [hr _ hk.le,he _ (by omega),sharp_zero]),
    hz,h0,mul_one,one_mul,hr _ le_rfl,sharp]
  abel

def delta (A : Type*) [Ring A] : ℕ → A
  | 0 => 1
  | _+1 => 0

theorem determinant_trace {n : ℕ} (h0 : M 0 = 1) (hi : ∀ k ≤ n, Invariant q (M k))
    (he : ∀ i k, k ≤ n → defect q j M i k = 0)
    (hd : determinant M n = delta (Block A) n) :
    (∀ i, tr (defect q j M i (n+1)) = 0) ∧
      determinant M (n+1) = scalar (determinant M (n+1) 0 0) := by
  have hdet (i : Axis) : ⁅T (A:=A) i,determinant M (n+1)⁆ =
      scalar (tr (defect q j M i (n+1))) := by
    have hw : ⁅plus q j i,determinant M n⁆ = 0 := by
      rw [hd]
      cases n <;> simp [delta,Ring.lie_def]
    simpa only [hw,add_zero] using determinant_chain h0 hi (he i)
  have ht (i : Axis) : tr (defect q j M i (n+1)) = 0 := by
    apply twice_cancel
    rw [← trace_scalar,← hdet,tr_T_commute,mul_zero]
  exact ⟨ht,central (fun i => by rw [hdet,ht,scalar_zero])⟩

theorem determinant_change {N : ℕ → Block A} {n : ℕ} (h0 : M 0 = 1) (hn : N 0 = 1)
    (he : ∀ i < n, M i = N i) :
    determinant M n - determinant N n = scalar (tr (M n - N n)) := by
  have hd (k) (hk : k ≤ n) : dual M k - dual N k = sharp (M k - N k) := by
    rw [dual,dual,← sharp_sub,shift_change _ (fun i hi => he i (by omega))]
  rw [determinant,determinant,convolution_diff he (fun i hi => sub_eq_zero.mp
    ((hd i hi.le).trans (by rw [he _ hi,sub_self,sharp_zero]))),hd n le_rfl,hn,
    dual,shift,h0,sharp_one,mul_one,one_mul,sharp]
  abel

theorem determinant_equal {N : ℕ → Block A} {n : ℕ} (h0 : M 0 = 1) (hn : N 0 = 1)
    (he : ∀ i ≤ n, M i = N i) : determinant M n = determinant N n := by
  apply sub_eq_zero.mp
  rw [determinant_change h0 hn (fun i hi => he i hi.le),he n le_rfl,sub_self,tr_zero,scalar_zero]

theorem determinant_invariant {n : ℕ} (hi : ∀ k ≤ n, Invariant q (M k)) :
    Invariant q (determinant M n) := by
  intro a
  rw [determinant,convolution,Ring.lie_def,mul_sum,sum_mul,← sum_sub_distrib]
  apply sum_eq_zero
  intro i hii
  have hv : Invariant q (dual M (n-i)) :=
    (shift_invariant (fun k hk => hi k (by omega)) _).sharp
  rw [← Ring.lie_def,lie_prod,hi i (by simpa using hii) a,hv a,mul_zero,zero_mul,zero_add]

end Fundamental
end Kpz.Yangian.Corrected
