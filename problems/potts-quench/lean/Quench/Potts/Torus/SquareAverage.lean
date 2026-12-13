module

public import Quench.Potts.Torus.SquareWindow
public import Quench.Potts.Columns.Marks

/-!
# The full susceptibility and the second moment on a small block

Translation invariance identifies the susceptibility with the squared
mean of the entire torus, integrated against its unnormalized weight.
The mixed product of that mean with any block mean has the same
integral. Positivity then gives the comparison for every block size.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.SpinTorus

open Heat Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] {a r : ℝ}
  {n m j : ℕ} [NeZero n] [NeZero m]

def point (a r : ℝ) (f : C → ℝ) (i : Fin m) (j : Fin n) :=
  twoMarks (transfer C n a r) f f i j

def susceptibility (a r : ℝ) (f : C → ℝ) (n m : ℕ) [NeZero n] [NeZero m] :=
  intervalMean m fun i => intervalMean n fun j => point a r f i j

def total (f : C → ℝ) (x : Fin m → Fin n → C) :=
  intervalMean m fun i => intervalMean n fun j => f (x i j)

theorem point_sum (a r : ℝ) (f : C → ℝ) (i : Fin m) (j : Fin n) :
    point a r f i j =
      ∑ x : Fin m → Fin n → C, weight a r x * f (x 0 0) * f (x i j) := by
  rw [point, twoMarks_paths]
  rfl

theorem point_swap (a r : ℝ) (f : C → ℝ) (i : Fin m) (j : Fin n) :
    point a r f i j = point a r f j i := by
  rw [point_sum,point_sum]
  refine Fintype.sum_equiv (Twist.transposeArray (Fin m) (Fin n) C) _ _ fun x => ?_
  rw [weight_swap]
  rfl

theorem susceptibility_sum (a r : ℝ) (f : C → ℝ) :
    susceptibility a r f n m =
      ∑ x : Fin m → Fin n → C, weight a r x * total f x * f (x 0 0) := by
  simp only [susceptibility, point_sum, intervalMean_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [total,mul_intervalMean]
  ring

def translate (i : Fin m) (j : Fin n) : Equiv.Perm (Fin m → Fin n → C) :=
  (Equiv.addLeft i).symm.arrowCongr ((Equiv.addLeft j).symm.arrowCongr (Equiv.refl C))

omit [Fintype C] [DecidableEq C] in
theorem translate_apply (i : Fin m) (j : Fin n) (x : Fin m → Fin n → C)
    (s : Fin m) (k : Fin n) : translate i j x s k = x (i+s) (j+k) := rfl

omit [Fintype C] [DecidableEq C] in
theorem total_translate (f : C → ℝ) (x : Fin m → Fin n → C) (i : Fin m) (j : Fin n) :
    total f (translate i j x) = total f x := by
  have he (s : Fin m) : intervalMean n (fun k => f (translate i j x s k)) =
      intervalMean n (fun k => f (x (i+s) k)) :=
    congrArg ((n:ℝ)⁻¹ * ·) (Equiv.sum_comp (Equiv.addLeft j) (fun k => f (x (i+s) k)))
  unfold total
  simp only [he]
  exact congrArg ((m:ℝ)⁻¹ * ·)
    (Equiv.sum_comp (Equiv.addLeft i) (fun s => intervalMean n fun k => f (x s k)))

theorem weight_translate (a r : ℝ) (x : Fin m → Fin n → C) (i : Fin m) (j : Fin n) :
    weight a r (translate i j x) = weight a r x := by
  rw [weight_eq, weight_eq, Twist.weight, Twist.weight]
  conv_rhs => rw [← Equiv.prod_comp (Equiv.addLeft i)]
  refine prod_congr rfl fun s _ => ?_
  conv_rhs => rw [← Equiv.prod_comp (Equiv.addLeft j)]
  refine prod_congr rfl fun k _ => ?_
  simp [Twist.plain, translate_apply, finRotate_apply, add_assoc]

theorem cross_site (a r : ℝ) (f : C → ℝ) (i : Fin m) (j : Fin n) :
    (∑ x : Fin m → Fin n → C, weight a r x * total f x * f (x i j)) =
      susceptibility a r f n m := by
  rw [susceptibility_sum]
  conv_rhs => rw [← Equiv.sum_comp (translate i j)]
  simp only [weight_translate, total_translate, translate_apply, add_zero]

theorem cross_sample (a r : ℝ) (f : C → ℝ) (j k : ℕ) [NeZero j] [NeZero k] :
    (∑ x : Fin m → Fin n → C, weight a r x * total f x * sample j (sample k f) x) =
      susceptibility a r f n m := by
  simp only [sample, ← mul_intervalMean, ← intervalMean_sum, cross_site, intervalMean_const]

omit [Fintype C] [DecidableEq C] in
theorem sample_full (f : C → ℝ) (x : Fin m → Fin n → C) :
    sample m (sample n f) x = total f x := by
  have he {d : ℕ} [NeZero d] (k : Fin d) : Fin.ofNat d k.val = k :=
    Fin.ext (Nat.mod_eq_of_lt k.isLt)
  simp only [sample, total, he]

theorem susceptibility_square (a r : ℝ) (f : C → ℝ) :
    susceptibility a r f n m = ∑ x : Fin m → Fin n → C, weight a r x * total f x ^ 2 := by
  have h := cross_sample (n := n) (m := m) a r f m n
  simpa only [sample_full,sq,mul_assoc] using h.symm

omit [NeZero m] in
theorem block_full (a r : ℝ) (f : C → ℝ) :
    blockSum a r f n n n = susceptibility a r f n n := by
  rw [block_sum a r f le_rfl, susceptibility_square]
  simp only [sample_full]

theorem jensen [NeZero j] (a : ℝ) (hq : q C * r^2 = 1) (hr : 0 < r)
    (f : C → ℝ) (hm : j ≤ m) :
    susceptibility a r f n m ≤ blockSum a r f n m j := by
  have h : 0 ≤ ∑ x : Fin m → Fin n → C, weight a r x *
      (total f x - sample j (sample j f) x)^2 :=
    sum_nonneg fun x _ => mul_nonneg (weight_nonneg a hq hr x) (sq_nonneg _)
  have he (w u v : ℝ) : w * (u-v)^2 = w*u^2 - 2*(w*u*v) + w*v^2 := by ring
  simp only [he,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,
    ← susceptibility_square,cross_sample] at h
  rw [block_sum a r f hm]
  linarith

end Quench.Potts.SpinTorus
