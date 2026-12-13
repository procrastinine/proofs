module

public import Quench.Potts.Torus.BoxMean

/-!
# Averages of reflected local measurements

The mean square of a translated block has a triangular kernel in
each coordinate. Its lower bound by the full-period average holds
for every mark. The reverse estimate uses nonnegative correlations.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.SpinTorus.BoxMark

open Matrix Heat
variable {C : Type*} {j n m t a b : ℕ} {r c d l : ℝ} {P : Bulk l}
variable [Fintype C] [DecidableEq C] {k h : ℕ} (Y : BoxMark C j)
local notation "w₀" => weight (scale P) (bond l)
local notation "Z" => unmarked C (scale P) (bond l)
variable [NeZero n] [NeZero m]

def patch (k : ℕ) (x : ArrayAt C n m) :=
  intervalMean k fun i => intervalMean k fun p =>
    Y.atSite (Fin.ofNat m i.val) (Fin.ofNat n p.val) x

def block (P : Bulk l) (n m k : ℕ) [NeZero n] [NeZero m] :=
  ∑ x : ArrayAt C n m, weight (scale P) (bond l) x * Y.patch k x ^ 2

def line (P : Bulk l) (n k : ℕ) [NeZero n] (i : Fin m) :=
  intervalMean k fun p => intervalMean k fun q =>
    Y.pair P i (Fin.ofNat n q.val - Fin.ofNat n p.val)

omit [Fintype C] [DecidableEq C] in
theorem patch_swap (k : ℕ) (x : ArrayAt C n m) :
    Y.patch k x = Y.turn.patch k (Twist.transposeArray _ _ _ x) := by
  unfold patch
  rw [intervalMean_comm]
  rfl

theorem block_swap (P : Bulk l) (k : ℕ) :
    Y.block P n m k = Y.turn.block P m n k := by
  refine Fintype.sum_equiv (Twist.transposeArray (Fin m) (Fin n) C) _ _ fun x => ?_
  rw [weight_swap,Y.patch_swap]

theorem block_paths (P : Bulk l) (k : ℕ) :
    Y.block P n m k =
      intervalMean k fun i => intervalMean k fun p =>
        intervalMean k fun s => intervalMean k fun q =>
          Y.pair P (Fin.ofNat m s.val - Fin.ofNat m i.val)
            (Fin.ofNat n q.val - Fin.ofNat n p.val) := by
  simp only [block,← Y.pair_shift,intervalMean_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [patch,intervalMean_mul,mul_intervalMean,sq,mul_assoc]

theorem block_lines (P : Bulk l) (k : ℕ) :
    Y.block P n m k = intervalMean k fun i => intervalMean k fun s =>
      Y.line P n k (Fin.ofNat m s.val-Fin.ofNat m i.val) := by
  rw [block_paths]
  refine intervalMean_ext fun i => ?_
  rw [intervalMean_comm]
  rfl

theorem line_reverse (P : Bulk l) (k : ℕ) (i : Fin m) :
    Y.line P n k (-i) = Y.line P n k i := by
  rw [line,line,intervalMean_comm]
  refine intervalMean_ext fun p => intervalMean_ext fun q => ?_
  rw [← Y.pair_reverse P i,neg_sub]

theorem line_distance (P : Bulk l) (hk : k ≤ m) (i s : Fin k) :
    Y.line P n k (Fin.ofNat m s.val-Fin.ofNat m i.val) =
      Y.line P n k (Fin.ofNat m (distance i s)) := by
  have h₀ (p : Fin k) : Fin.ofNat m p.val = Fin.castLE hk p :=
    Fin.ext (Nat.mod_eq_of_lt (p.isLt.trans_le hk))
  have h₁ (a b : Fin k) (hab : a ≤ b) :
      Fin.ofNat m b.val-Fin.ofNat m a.val = Fin.ofNat m (distance a b) := by
    rw [h₀,h₀]
    apply Fin.ext
    rw [Fin.sub_val_of_le (by exact hab)]
    change b.val - a.val = distance a b % m
    rw [Nat.mod_eq_of_lt ((distance_lt _ _).trans_le hk),distance,Nat.sub_eq_zero_of_le hab,zero_add]
  rcases le_total i s with h|h
  · rw [h₁ _ _ h]
  rw [← Y.line_reverse,neg_sub,h₁ _ _ h,show distance s i = distance i s from add_comm _ _]

theorem block_distance (P : Bulk l) (hk : k ≤ m) :
    Y.block P n m k = intervalMean k fun i => intervalMean k fun s =>
      Y.line P n k (Fin.ofNat m (distance i s)) := by
  rw [block_lines]
  exact intervalMean_ext fun i => intervalMean_ext fun s => Y.line_distance P hk i s

variable [Nonempty C] (D : Calibrated C P)

include D in
theorem jensen [NeZero k] : Y.global P n m ≤ Y.block P n m k := by
  have h : 0 ≤ ∑ x : ArrayAt C n m, w₀ x * (Y.average x - Y.patch k x)^2 :=
    sum_nonneg fun x _ => mul_nonneg (weight_nonneg _ (bond_dual D)
      (bond_pos D.ang D.acute) x) (sq_nonneg _)
  have he (w u v : ℝ) : w * (u-v)^2 = w*u^2 - 2*(w*u*v) + w*v^2 := by ring
  have hc : (∑ x : ArrayAt C n m, w₀ x * Y.average x * Y.patch k x) = Y.global P n m := by
    simp only [patch,← mul_intervalMean,← intervalMean_sum,Y.average_cross,intervalMean_const]
  simp only [he,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,← global_square,hc] at h
  unfold block
  linarith

omit [Nonempty C] in
theorem block_restrict (P : Bulk l) (hp : ∀ (i : Fin m) (p : Fin n), 0 ≤ Y.pair P i p)
    (hk : 0 < k) (hn : k ≤ n) (hm : k ≤ m) :
    Y.block P n m k ≤ ((n:ℝ)/k) * ((m:ℝ)/k) * Y.global P n m := by
  let : NeZero k := ⟨hk.ne'⟩
  rw [block_paths,global]
  refine le_trans ?_ (intervalMean_const (j := k) _).le
  refine intervalMean_mono fun i => ?_
  refine le_trans ?_ (intervalMean_const (j := k) _).le
  refine intervalMean_mono fun p => ?_
  refine le_trans (intervalMean_mono fun s =>
    intervalMean_subset (hp _) hk hn (Fin.ofNat n p.val)) ?_
  rw [mul_intervalMean,mul_assoc]
  refine mul_le_mul_of_nonneg_left
    (intervalMean_subset (w := fun i => intervalMean n (Y.pair P i)) ?_ hk hm _) (by positivity)
  exact fun i => mul_nonneg (by positivity) (sum_nonneg fun p _ => hp i p)

include D in
theorem line_bound [NeZero k] (i : Fin m) :
    Y.line P n k i ≤ Y.pair P (0:Fin m) (0:Fin n) := by
  refine le_trans ?_ (intervalMean_const (j := k) _).le
  refine intervalMean_mono fun a => ?_
  refine le_trans ?_ (intervalMean_const (j := k) _).le
  exact intervalMean_mono fun b => Y.pair_bound D i _

omit [Nonempty C] in
theorem line_nonneg (P : Bulk l) (hp : ∀ (i : Fin m) (p : Fin n), 0 ≤ Y.pair P i p)
    (i : Fin m) : 0 ≤ Y.line P n k i :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ =>
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => hp i _))

end Quench.Potts.SpinTorus.BoxMark
