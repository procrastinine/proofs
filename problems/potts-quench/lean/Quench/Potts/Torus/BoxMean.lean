module

public import Quench.Potts.Torus.BoxMark
public import Quench.Potts.Torus.SquareRestrict

/-!
# Means, centred correlations and variance of a local mark

The full torus mean of the autocorrelation is the second moment
of the spatial and temporal average. In particular it controls
the change of centring exactly.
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

def mean (P : Bulk l) (n m : ℕ) [NeZero n] [NeZero m] :=
  Y.first P n m / unmarked C (scale P) (bond l) n m

def global (P : Bulk l) (n m : ℕ) [NeZero n] [NeZero m] :=
  intervalMean m fun i => intervalMean n fun p => Y.pair P i p

def variance (P : Bulk l) (n m : ℕ) [NeZero n] [NeZero m] :=
  (Y.center (Y.mean P n m)).global P n m

def average (x : ArrayAt C n m) :=
  intervalMean m fun i => intervalMean n fun p => Y.atSite i p x

omit [Fintype C] [DecidableEq C] in
theorem average_translate (x : ArrayAt C n m) (i : Fin m) (p : Fin n) :
    Y.average (translate i p x) = Y.average x := by
  have he (k : Fin m) : intervalMean n (fun q => Y.atSite k q (translate i p x)) =
      intervalMean n (fun q => Y.atSite (i+k) q x) := by
    simp only [intervalMean,Y.atSite_translate]
    exact congrArg ((n:ℝ)⁻¹ * ·) (Equiv.sum_comp (Equiv.addLeft p) (fun q => Y.atSite (i+k) q x))
  unfold average
  simp only [he]
  exact congrArg ((m:ℝ)⁻¹ * ·)
    (Equiv.sum_comp (Equiv.addLeft i) (fun k => intervalMean n fun q => Y.atSite k q x))

theorem average_cross (P : Bulk l) (i : Fin m) (p : Fin n) :
    (∑ x : ArrayAt C n m, weight (scale P) (bond l) x * Y.average x * Y.atSite i p x) = Y.global P n m := by
  unfold global
  simp only [pair,intervalMean_sum]
  conv_rhs => rw [← Equiv.sum_comp (translate i p)]
  refine sum_congr rfl fun x _ => ?_
  simp only [mul_intervalMean,weight_translate,Y.atSite_translate,add_zero]
  rw [mul_right_comm]
  congr 1
  simpa only [average,Y.atSite_translate] using (Y.average_translate x i p).symm

theorem global_square (P : Bulk l) :
    Y.global P n m = ∑ x : ArrayAt C n m, weight (scale P) (bond l) x * Y.average x ^ 2 := by
  conv_rhs =>
    simp only [sq,← mul_assoc]
    arg 2;ext x
    rhs;rw [average]
  simp only [← mul_intervalMean,← intervalMean_sum,Y.average_cross,intervalMean_const]

theorem global_turn (P : Bulk l) :
    Y.global P n m = Y.turn.global P m n := by
  rw [global,global,intervalMean_comm]
  exact intervalMean_ext fun p => intervalMean_ext fun i => Y.pair_turn P i p

theorem first_center (P : Bulk l) (c : ℝ) :
    (Y.center c).first P n m = Y.first P n m - c * unmarked C (scale P) (bond l) n m := by
  simp only [first,atSite_center,mul_sub,sum_sub_distrib,← sum_mul,unmarked_eq,mul_comm c]

theorem pair_center (P : Bulk l) (c : ℝ) (i : Fin m) (p : Fin n) :
    (Y.center c).pair P i p = Y.pair P i p - 2*c*Y.first P n m + c^2*unmarked C (scale P) (bond l) n m := by
  have he (w x y : ℝ) :
      w*(x-c)*(y-c)=w*x*y-c*(w*x)-c*(w*y)+c^2*w := by ring
  simp only [pair,atSite_center,he,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,
    first_site,unmarked_eq]
  ring

theorem global_center (P : Bulk l) (c : ℝ) :
    (Y.center c).global P n m = Y.global P n m - 2*c*Y.first P n m + c^2*unmarked C (scale P) (bond l) n m := by
  have he (u v : ℝ) : u-v = u+ -v := sub_eq_add_neg _ _
  simp only [global,pair_center,he,intervalMean_add,intervalMean_const]

variable [Nonempty C] (D : Calibrated C P)
include D

theorem partition_pos (n m : ℕ) : 0 < Z n m :=
  (pow_pos (growth_pos D n) m).trans_le (unmarked_lower D n m)

theorem global_nonneg : 0 ≤ Y.global P n m := by
  rw [global_square]
  exact sum_nonneg fun x _ => mul_nonneg
    (weight_nonneg _ (bond_dual D) (bond_pos D.ang D.acute) x) (sq_nonneg _)

theorem variance_nonneg : 0 ≤ Y.variance P n m := global_nonneg _ D

theorem mean_turn : Y.mean P n m = Y.turn.mean P m n := by
  rw [mean,mean,first_turn,unmarked_swap D (NeZero.pos n) (NeZero.pos m)]

theorem variance_turn : Y.variance P n m = Y.turn.variance P m n := by
  rw [variance,variance,global_turn,center_turn,Y.mean_turn D]

theorem mean_mul : Y.mean P n m * Z n m = Y.first P n m := by
  rw [mean,div_mul_cancel₀ _ (partition_pos D n m).ne']

theorem centered_pair (c : ℝ) (i : Fin m) (p : Fin n) :
    (Y.center c).pair P i p = (Y.center (Y.mean P n m)).pair P i p +
      Z n m * (Y.mean P n m-c)^2 := by
  rw [pair_center,pair_center,← Y.mean_mul D]
  ring

theorem centered_global (c : ℝ) :
    (Y.center c).global P n m = Y.variance P n m + Z n m * (Y.mean P n m-c)^2 := by
  rw [variance,global_center,global_center,← Y.mean_mul D]
  ring

theorem contact_nonneg : 0 ≤ Y.pair P (0:Fin m) (0:Fin n) := by
  rw [← Y.pair_square P 0 0]
  exact sum_nonneg fun x _ => mul_nonneg
    (weight_nonneg _ (bond_dual D) (bond_pos D.ang D.acute) x) (sq_nonneg _)

theorem mean_bound : Z n m * (Y.mean P n m)^2 ≤ Y.pair P (0:Fin m) (0:Fin n) := by
  have he := (Y.center (Y.mean P n m)).contact_nonneg (n := n) (m := m) D
  rw [pair_center,← Y.mean_mul D] at he
  linarith

theorem pair_bound (i : Fin m) (p : Fin n) :
    Y.pair P i p ≤ Y.pair P (0:Fin m) (0:Fin n) := by
  have he : 0 ≤ ∑ x : ArrayAt C n m, w₀ x * (Y.atSite 0 0 x - Y.atSite i p x)^2 :=
    sum_nonneg fun x _ => mul_nonneg
      (weight_nonneg _ (bond_dual D) (bond_pos D.ang D.acute) x) (sq_nonneg _)
  have hu (w x y : ℝ) : w*(x-y)^2 = w*x^2 - 2*(w*x*y) + w*y^2 := by ring
  simp only [hu,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,pair_square] at he
  change 0 ≤ Y.pair P (0:Fin m) (0:Fin n) - 2*Y.pair P i p + _ at he
  linarith

end Quench.Potts.SpinTorus.BoxMark
