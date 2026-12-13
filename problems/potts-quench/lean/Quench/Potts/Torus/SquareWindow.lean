module

public import Quench.Matrices.GramPaths
public import Quench.Potts.Torus.SquareTransfer

/-!
# Shortening either period of a square spin average

The trace of the squared block average has two representations, one
for each orientation of the torus. Both include coinciding marks.
Shortening one period costs the vacuum eigenvalue in the orthogonal
direction raised to the number of steps removed.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.SpinTorus

open Heat Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] {a r : ℝ} {m n j k : ℕ}

def weight (a r : ℝ) (x : Fin m → Fin n → C) :=
  pathWeight (transfer C n a r) x

theorem weight_eq (a r : ℝ) (x : Fin m → Fin n → C) :
    weight a r x = Twist.weight (Twist.plain C (finRotate n)) (Twist.plain C (finRotate m))
      a (a*r) x := by
  simp only [weight, pathWeight, transfer, Twist.square_apply, Twist.weight]
  rfl

theorem weight_swap (a r : ℝ) (x : Fin m → Fin n → C) :
    weight a r x = weight a r (Twist.transposeArray (Fin m) (Fin n) C x) := by
  rw [weight_eq,weight_eq]
  exact Twist.exchange_weight _ _ (fun _ _ => Commute.refl _) _ _ _

theorem weight_nonneg (a : ℝ) (hq : q C * r^2 = 1) (hr : 0 < r)
    (x : Fin m → Fin n → C) : 0 ≤ weight a r x :=
  prod_nonneg (s := univ) fun i _ => transfer_nonneg n a hq hr (x i) (x (finRotate m i))

variable [NeZero n]

def blockSum (a r : ℝ) (f : C → ℝ) (n m j : ℕ) [NeZero n] :=
  block (transfer C n a r) (sample j f) j m

omit [NeZero n] in
theorem block_nonneg (a : ℝ) (hq : q C * r^2 = 1) (f : C → ℝ) (n m j : ℕ) [NeZero n] :
    0 ≤ blockSum a r f n m j :=
  (gram n a hq).block_nonneg _ _ _

variable [NeZero m]

theorem block_sum (a r : ℝ) (f : C → ℝ) (hm : j ≤ m) :
    blockSum a r f n m j =
      ∑ x : Fin m → Fin n → C, weight a r x * sample j (sample j f) x ^ 2 :=
  block_path (transfer C n a r) (sample j f) hm

omit [Fintype C] [DecidableEq C] in
theorem sample_swap (j : ℕ) (f : C → ℝ) (x : Fin m → Fin n → C) :
    sample j (sample j f) x =
      sample j (sample j f) (Twist.transposeArray (Fin m) (Fin n) C x) := by
  unfold sample
  rw [intervalMean_comm]
  rfl

theorem block_swap (a r : ℝ) (f : C → ℝ) (hn : j ≤ n) (hm : j ≤ m) :
    blockSum a r f n m j = blockSum a r f m n j := by
  rw [block_sum a r f hm, block_sum a r f hn]
  refine Fintype.sum_equiv (Twist.transposeArray (Fin m) (Fin n) C) _ _ fun x => ?_
  rw [weight_swap, sample_swap]

variable [Nonempty C]

omit [NeZero m] in
theorem shorten_time (Ω : Vacuum (finRotate n) C) (a : ℝ) (hq : q C * r^2 = 1)
    (hr : 0 < r) (f : C → ℝ) (hj : j ≤ k) (hk : k ≤ m) :
    blockSum a r f n m j ≤ vacuum Ω a r ^ (m-k) * blockSum a r f n k j :=
  (gram n a hq).block_shorten (transfer_largest Ω a hq hr) _ hj hk

theorem shorten_space [NeZero k] (Ω : Vacuum (finRotate m) C)
    (a : ℝ) (hq : q C * r^2 = 1) (hr : 0 < r) (f : C → ℝ)
    (hm : j ≤ m) (hj : j ≤ k) (hk : k ≤ n) :
    blockSum a r f n m j ≤ vacuum Ω a r ^ (n-k) * blockSum a r f k m j := by
  rw [block_swap a r f (hj.trans hk) hm, block_swap a r f hj hm]
  exact shorten_time Ω a hq hr f hj hk

theorem shorten_square (Ω : Vacuum (finRotate n) C) (Ψ : Vacuum (finRotate m) C)
    (a : ℝ) (hq : q C * r^2 = 1) (hr : 0 < r) (f : C → ℝ) (hj : j ≤ m) (hm : m ≤ n) :
    blockSum a r f n n j ≤
      (vacuum Ω a r * vacuum Ψ a r)^(n-m) * blockSum a r f m m j := by
  rw [mul_pow, mul_assoc]
  refine (shorten_time Ω a hq hr f hj hm).trans ?_
  exact mul_le_mul_of_nonneg_left (shorten_space Ψ a hq hr f hj hj hm)
    (pow_nonneg (sq_nonneg _) _)

end Quench.Potts.SpinTorus
