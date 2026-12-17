import Kpz.YangianCorrected.CoefficientIteration

/-!
# Construction and uniqueness for a rank-one Yangian module

For any finite-dimensional representation with adjoint-stable commutant
the defining relations imply the existence of a normalized fundamental
intertwiner. Uniqueness only uses the spin, level-one equations and
determinant of the two candidate series.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Fundamental

open Axis Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type*} [Ring A]

variable [Algebra ℂ A] {q j p l : Triple A} {M N : ℕ → Block A} {d : A}

structure Intertwiner (q j : Triple A) (M : ℕ → Block A) : Prop where
  base : M 0 = 1
  invariant : ∀ i, Invariant q (M i)
  intertwines : ∀ i, error q j (M i) (lag M i) = 0

structure Solution (q j : Triple A) (M : ℕ → Block A) : Prop extends Intertwiner q j M where
  normalized : ∀ i, determinant M i = delta (Block A) i

omit [Algebra ℂ A] in
theorem scalar_product (x y : A) : scalar (x*y) = scalar x * scalar y := by
  ext i k
  rw [scalar_mul]
  fin_cases i <;> fin_cases k <;> simp [scalar]

omit [Algebra ℂ A] in
theorem scalar_actions (hs : ∀ i, d*q i = p i*d) (hj : ∀ i, d*j i = l i*d) (i : Axis) :
    scalar d * plus q j i = plus p l i * scalar d ∧
    scalar d * minus q j i = minus p l i * scalar d := by
  have hu (i) : scalar d * lift j i = lift l i * scalar d := by
    simp only [lift,← scalar_product,hj]
  have he (i k) : scalar d * (T i * lift q k) = T i * lift p k * scalar d := by
    have hh : scalar d * T i = T i * scalar d := (separate (fun _ => d)).symm.mul i i
    rw [← mul_assoc,hh,mul_assoc,lift,← scalar_product,hs,scalar_product,lift,mul_assoc]
  have ht : scalar d * twist T (lift q) i = twist T (lift p) i * scalar d := by
    cases i <;> simp only [twist,two_mul,add_mul,mul_add,mul_sub,sub_mul,he]
  simp only [plus,minus,Pi.add_apply,Pi.sub_apply,add_mul,mul_add,mul_sub,sub_mul,ht,hu,and_self]

theorem determinant_transport (d : A) (hm : M 0 = 1) (hn : N 0 = 1) {n : ℕ}
    (he : ∀ i < n, scalar d * M i = N i * scalar d) :
    scalar d * determinant M n - determinant N n * scalar d =
      scalar (tr (scalar d * M n - N n * scalar d)) := by
  let D := fun k => scalar d * M k - N k * scalar d
  let E := fun k => scalar d * dual M k - dual N k * scalar d
  have hh (i) (hi : i ≤ n) : E i = sharp (D i) := by
    have hl : shift (-2) (fun k => scalar d * M k) i = scalar d * shift (-2) M i := by
      cases i <;> simp only [shift,Finset.mul_sum,mul_smul_comm]
    have hr : shift (-2) (fun k => N k * scalar d) i = shift (-2) N i * scalar d := by
      cases i <;> simp only [shift,Finset.sum_mul,smul_mul_assoc]
    unfold E D
    rw [dual,dual,← sharp_left,← sharp_right,← sharp_sub,← hl,← hr,
      shift_change _ (fun k hk => he k (by omega))]
  have hd : scalar d * determinant M n - determinant N n * scalar d =
      convolution D (dual M) n + convolution N E n := by
    simp only [determinant,convolution,D,E,Finset.mul_sum,Finset.sum_mul,
      ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by noncomm_ring
  have hz (i) (hi : i < n) : D i = 0 := sub_eq_zero.mpr (he i hi)
  rw [hd,convolution_top_left _ hz,convolution_top_right _ (fun i hi => by
    rw [hh i hi.le,hz _ hi,sharp_zero]),hh _ le_rfl,dual,shift,hm,sharp_one,hn,mul_one,one_mul]
  unfold D
  rw [sharp]
  abel

theorem Intertwiner.transport (hm : Intertwiner q j M) (hn : Intertwiner p l N)
    (hs : ∀ i, d*q i = p i*d) (hj : ∀ i, d*j i = l i*d)
    (hd : ∀ n, scalar d * determinant M n = determinant N n * scalar d) (n : ℕ) :
    scalar d * M n = N n * scalar d := by
  induction n using Nat.strong_induction_on with | ind n ih =>
  cases n with
  | zero => rw [hm.base,hn.base,mul_one,one_mul]
  | succ n =>
    have ht (i) : ⁅T (A:=A) i,scalar d * M (n+1)-N (n+1) * scalar d⁆ = 0 := by
      have hl := congrFun (hm.intertwines (n+1)) i
      have hr := congrFun (hn.intertwines (n+1)) i
      have ht : scalar d * T i = T i * scalar d := (separate (fun _ => d)).symm.mul i i
      obtain ⟨ha,hb⟩ := scalar_actions hs hj i
      have hi := ih n (by omega)
      simp only [error,solved,applyPair,lag,Pi.add_apply,Pi.zero_apply] at hl hr
      linear_combination (norm := (simp only [Ring.lie_def]; noncomm_ring))
        scalar d * hl - hr * scalar d - ht * M (n+1) + N (n+1) * ht -
        ha * M n + N n * hb - plus p l i * hi + hi * minus q j i
    have hc := central ht
    have hk := determinant_transport d hm.base hn.base ih
    rw [hd,sub_self,hc,trace_scalar] at hk
    have hz := congrArg (fun X : Block A => X 0 0) hk
    have hz' : 2 * (scalar d * M (n+1) - N (n+1) * scalar d) 0 0 = 2 * 0 :=
      by rw [mul_zero]; exact hz.symm
    exact sub_eq_zero.mp (hc.trans (by rw [twice_cancel hz',scalar_zero]))

theorem Solution.transport (hm : Solution q j M) (hn : Solution p l N)
    (hs : ∀ i, d*q i = p i*d) (hj : ∀ i, d*j i = l i*d) (n : ℕ) :
    scalar d * M n = N n * scalar d := by
  apply hm.toIntertwiner.transport hn.toIntertwiner hs hj _ n
  intro k
  rw [hm.normalized,hn.normalized]
  cases k <;> simp [delta]

theorem Solution.unique (hm : Solution q j M) (hn : Solution q j N) : M = N := by
  funext n
  simpa only [scalar_one,mul_one,one_mul] using hm.transport hn
    (d:=1) (fun _ => by rw [mul_one,one_mul]) (fun _ => by rw [mul_one,one_mul]) n

section Matrices

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S J : Triple (Matrix ι ι ℂ)}

theorem next_step (hq : Spin S) (hj : Covariant S J) (hc : Closed S J)
    (hs : residual S J = 0) (n : ℕ) {M : ℕ → Block (Matrix ι ι ℂ)}
    (h0 : M 0 = 1) (hn : M (n+1) = 0)
    (hi : ∀ k, Invariant S (M k)) (he : ∀ k ≤ n, error S J (M k) (lag M k) = 0)
    (hd : determinant M n = delta _ n) :
    Invariant S (step S J M n) ∧ error S J (step S J M n) (M n) = 0 ∧
      scalar (tr (step S J M n)) = -determinant M (n+1) := by
  obtain ⟨ht,hg⟩ := determinant_trace h0 (fun k _ => hi k)
    (j:=J) (fun i k hk => congrFun (he k hk) i) hd
  have hp : error S J (lag M n) (lag (lag M) n) = 0 := by
    cases n with
    | zero => exact error_zero _ _
    | succ n => exact he _ (by omega : n ≤ n+1)
  have hu (i : Axis) : tr (error S J 0 (M n) i) = 0 := by
    simpa only [defect,lag,hn] using ht i
  obtain ⟨hx,_,hex⟩ := solve_traceless hq hj hc hs (hi n) (lag_invariant hi n)
    (lag_invariant (lag_invariant hi) n) (he _ le_rfl) hp hu
  exact ⟨hx.sub_half (determinant_invariant (fun k _ => hi k)),
    error_sub_half hex hg,step_det S J n hg⟩

theorem partial_solution (hq : Spin S) (hj : Covariant S J) (hc : Closed S J)
    (hs : residual S J = 0) (n : ℕ) :
    let M := partialSeries S J n
    (∀ k, Invariant S (M k)) ∧ (∀ k ≤ n, error S J (M k) (lag M k) = 0) ∧
      determinant M n = delta _ n := by
  induction n with
  | zero =>
    refine ⟨?_,?_,determinant_start _ (partial_base _ _ _)⟩
    · intro i
      cases i with
      | zero => exact invariant_one _
      | succ i => exact invariant_zero _
    · intro i hi
      obtain rfl : i = 0 := by omega
      exact error_one _ _
  | succ n ih =>
    let M := partialSeries S J n
    let N := partialSeries S J (n+1)
    obtain ⟨hi,he,hd⟩ := ih
    have hm : M (n+1) = 0 := partial_zero _ _ (by omega)
    have hn : N (n+1) = step S J M n := series_next _ _ _
    obtain ⟨hx,hg,ht⟩ := next_step hq hj hc hs n (partial_base _ _ _) hm hi he hd
    have ho (k) (hk : k < n+1) : N k = M k :=
      (partial_agrees S J hk.le).trans (partial_agrees S J (by omega)).symm
    refine ⟨?_,?_,?_⟩
    · intro k
      change Invariant S (N k)
      by_cases hk : k = n+1
      · rwa [hk,hn]
      · unfold N
        rw [partialSeries,Function.update_of_ne hk]
        exact hi k
    · intro k hk
      have hl : lag N k = lag M k := by
        cases k with
        | zero => rfl
        | succ k => exact ho k (by omega)
      change error S J (N k) (lag N k) = 0
      rw [hl]
      rcases hk.eq_or_lt with h | h
      · rw [h,hn,lag,hg]
      · rw [ho k h]
        exact he k (by omega)
    · have h := determinant_change (M:=N) (N:=M) (partial_base _ _ _) (partial_base _ _ _) ho
      change scalar (tr (step S J M n)) = -determinant M (n+1) at ht
      rw [hn,hm,sub_zero,ht] at h
      exact (sub_eq_iff_eq_add.mp h).trans (neg_add_cancel _)

theorem solution (hq : Spin S) (hj : Covariant S J) (hc : Closed S J)
    (hs : residual S J = 0) : Solution S J (series S J) := by
  refine ⟨⟨rfl,fun n => (partial_solution hq hj hc hs n).1 n,?_⟩,?_⟩
  · intro n
    have he := (partial_solution hq hj hc hs n).2.1 n le_rfl
    cases n with
    | zero => exact he
    | succ n =>
      rw [lag,partial_agrees _ _ (by omega : n ≤ n+1)] at he
      exact he
  · intro n
    exact (determinant_equal (partial_base _ _ n) (series_zero S J)
      (fun _ h => partial_agrees _ _ h)).symm.trans (partial_solution hq hj hc hs n).2.2

end Matrices

end Fundamental
end Kpz.Yangian.Corrected

