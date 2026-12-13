module

public import Monitored.ProductMean
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Loss of information about an inner event as the observed boundary grows
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Monitored.Clock

namespace Mixing

/-- On a fixed survival event, v is the conditional probability of an
initial event as a function of a finite boundary partition. -/
structure View where
  X : Type
  finite : Fintype X
  p : X → ℝ
  v : X → ℝ
  nonneg (x : X) : 0 ≤ p x
  mass : ∑ x, p x = 1
  unit (x : X) : v x ∈ Set.Icc (0 : ℝ) 1

attribute [instance] View.finite

namespace View

variable (U : View)

def mean := ∑ x, U.p x * U.v x
def second := ∑ x, U.p x * (U.v x)^2
def dispersion := ∑ x, ∑ y, U.p x * U.p y * (U.v x - U.v y)^2

theorem diff (x y : U.X) : (U.v x - U.v y)^2 ≤ 1 := by
  have ha : 0 ≤ 1 - (U.v x - U.v y) := by linarith [(U.unit x).2,(U.unit y).1]
  have hb : 0 ≤ 1 + (U.v x - U.v y) := by linarith [(U.unit x).1,(U.unit y).2]
  linarith only [mul_nonneg ha hb]

theorem second_le : U.second ≤ 1 := by
  refine le_trans (sum_le_sum fun x _ => mul_le_of_le_one_right (U.nonneg x) ?_) U.mass.le
  nlinarith [(U.unit x).1,(U.unit x).2]

theorem second_nonneg : 0 ≤ U.second := sum_nonneg fun _ _ => mul_nonneg (U.nonneg _) (sq_nonneg _)

theorem nonneg_dispersion : 0 ≤ U.dispersion :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (U.nonneg _) (U.nonneg _)) (sq_nonneg _)

theorem centred (v : ℝ) :
    (∑ x, U.p x * (U.v x - v)^2) = U.second - 2 * v * U.mean + v^2 := by
  have h (x) : U.p x * (U.v x - v)^2 =
      U.p x * (U.v x)^2 - 2 * v * (U.p x * U.v x) + U.p x * v^2 := by ring
  simp only [h,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,U.mass,one_mul,second,mean]

theorem identity : U.dispersion = 2 * (U.second - U.mean ^ 2) := by
  have h (x) : (∑ y, U.p x * U.p y * (U.v x - U.v y)^2) =
      U.p x * U.second - 2 * U.mean * (U.p x * U.v x) + U.p x * (U.v x)^2 := by
    have hs (y) : (U.v x - U.v y)^2 = (U.v y - U.v x)^2 := by ring
    simp only [mul_assoc,← mul_sum,hs]
    rw [U.centred]
    ring
  unfold dispersion
  simp only [h,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,U.mass,one_mul]
  unfold second mean
  ring

end View

/-- Reverse conditional expectation is propagated through a forward kernel.
No regularity is required at zero mass states. -/
structure Step (U V : View) where
  K : U.X → V.X → ℝ
  nonneg (x y) : 0 ≤ K x y
  one (x) : ∑ y, K x y = 1
  marginal (y) : ∑ x, U.p x * K x y = V.p y
  mark (y) : ∑ x, U.p x * K x y * U.v x = V.p y * V.v y

namespace Step

variable {U V : View} (T : Step U V)

include T in
theorem mean : U.mean = V.mean := by
  refine Eq.trans ?_ (sum_congr rfl fun y _ => T.mark y)
  rw [sum_comm]
  simp only [← sum_mul,← mul_sum,T.one,mul_one]
  rfl

def lost (x : U.X) := ∑ y, T.K x y * (U.v x - V.v y)^2

theorem lost_nonneg (x : U.X) : 0 ≤ T.lost x :=
  sum_nonneg fun _ _ => mul_nonneg (T.nonneg _ _) (sq_nonneg _)

theorem loss : (∑ x, U.p x * T.lost x) = U.second - V.second := by
  have hx (x) : (∑ y, U.p x * T.K x y * (U.v x - V.v y)^2) =
      U.p x * U.v x ^ 2 + ∑ y, (U.p x * T.K x y * (V.v y)^2 -
        2 * V.v y * (U.p x * T.K x y * U.v x)) := by
    have h (y) : U.p x * T.K x y * (U.v x - V.v y)^2 =
        U.p x * T.K x y * U.v x ^ 2 + (U.p x * T.K x y * (V.v y)^2 -
        2 * V.v y * (U.p x * T.K x y * U.v x)) := by ring
    rw [sum_congr rfl (fun y _ => h y), sum_add_distrib]
    congr 1
    rw [← sum_mul,← mul_sum,T.one,mul_one]
  unfold lost
  simp only [mul_sum,← mul_assoc]
  simp only [hx,sum_add_distrib]
  rw [sum_comm (f := fun x y => U.p x * T.K x y * (V.v y)^2 -
        2 * V.v y * (U.p x * T.K x y * U.v x))]
  have h (y) : (∑ x, (U.p x * T.K x y * (V.v y)^2 -
        2 * V.v y * (U.p x * T.K x y * U.v x))) = -(V.p y * V.v y ^ 2) := by
    rw [sum_sub_distrib,← sum_mul,← mul_sum,T.marginal, T.mark]
    ring
  simp only [h,sum_neg_distrib]
  rfl

include T in
theorem contracts : V.dispersion ≤ U.dispersion := by
  rw [View.identity, View.identity, T.mean]
  have h : 0 ≤ U.second - V.second := T.loss ▸
    sum_nonneg (s := univ) fun x _ => mul_nonneg (U.nonneg x) (T.lost_nonneg x)
  linarith

end Step

end Mixing

end Monitored.Clock
