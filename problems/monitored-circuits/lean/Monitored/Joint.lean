module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# Positive joint laws for two observations
-/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped Kronecker

namespace Monitored.Exclusion

abbrev Table (X : Type*) := Matrix X X ℝ

variable {X U : Type*} [Fintype X] [Fintype U]

def bil (A : Table X) (f g : X → ℝ) := ∑ x, ∑ y, A x y * (f x * g y)

abbrev score (A : Table X) (f : X → ℝ) := bil A f f

structure Joint (A : Table X) : Prop where
  nonneg (x y : X) : 0 ≤ A x y
  mass : ∑ x, ∑ y, A x y = 1
  psd : A.PosSemidef

def Floor [DecidableEq X] (A : Table X) (d : ℝ) :=
  (A - d • (1 : Table X)).PosSemidef

theorem score_nonneg {A : Table X} (ha : A.PosSemidef) (f : X → ℝ) :
    0 ≤ score A f := by
  simpa only [star_trivial, dotProduct, mulVec, score, bil, mul_sum, mul_left_comm]
    using ha.dotProduct_mulVec_nonneg f

theorem bil_symm {A : Table X} (ha : A.PosSemidef) (f g : X → ℝ) :
    bil A f g = bil A g f := by
  unfold bil
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have h : A y x = A x y := by simpa using ha.1.apply x y
  rw [h,mul_comm (f y)]

theorem score_sub (A : Table X) (f g : X → ℝ) :
    score A (f-g) = score A f + score A g - bil A f g - bil A g f := by
  simp only [score,bil,← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [Pi.sub_apply]
  ring

theorem bil_cross {A : Table X} (ha : A.PosSemidef) (f g : X → ℝ) :
    bil A f g ≤ (score A f + score A g)/2 := by
  have h := score_nonneg ha (f-g)
  rw [score_sub,bil_symm ha g f] at h
  linarith

theorem triple_sum {V : Type*} [Fintype V] (F : X → U → V → ℝ) :
    ∑ x, ∑ y, ∑ z, F x y z = ∑ z, ∑ x, ∑ y, F x y z := by
  rw [sum_comm (s := univ) (t := univ) (f := fun z x => ∑ y, F x y z)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem bil_sum_left (A : Table X) (f : U → X → ℝ) (g : X → ℝ) :
    bil A (fun x => ∑ i, f i x) g = ∑ i, bil A (f i) g := by
  simp only [bil,sum_mul,mul_sum]
  exact triple_sum (fun x y i => A x y * (f i x * g y))

theorem bil_sum {A : Table X} (ha : A.PosSemidef) (f : U → X → ℝ) :
    score A (fun x => ∑ i, f i x) ≤ (Fintype.card U : ℝ) * ∑ i, score A (f i) := by
  calc
    _ = ∑ i, ∑ j, bil A (f i) (f j) := by
      rw [score,bil_sum_left]
      refine sum_congr rfl fun i _ => ?_
      rw [bil_symm ha,bil_sum_left]
      exact sum_congr rfl fun _ _ => bil_symm ha _ _
    _ ≤ ∑ i, ∑ j, (score A (f i) + score A (f j))/2 :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => bil_cross ha _ _
    _ = _ := by
      simp only [← sum_div, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
      ring

theorem Joint.score_le {A : Table X} (ha : Joint A)
    {f g : X → ℝ} (h : ∀ x, |f x| ≤ g x) : score A f ≤ score A g := by
  refine sum_le_sum fun x _ => sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left ?_ (ha.nonneg _ _)
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul (h x) (h y) (abs_nonneg _) ((abs_nonneg _).trans (h x)))

theorem bil_tensor (Q : Table U) (K : Table X) (f g : U × X → ℝ) :
    bil (Q ⊗ₖ K) f g = ∑ i, ∑ j, Q i j * bil K (fun x => f (i,x)) (fun x => g (j,x)) := by
  simp only [bil, Fintype.sum_prod_type, kronecker_apply, mul_sum, mul_assoc]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]

theorem score_floor [DecidableEq U] {Q : Table U} {K : Table X} {d : ℝ} (hq : Floor Q d)
    (hk : K.PosSemidef) (f : U × X → ℝ) :
    d * ∑ i, score K (fun x => f (i,x)) ≤ score (Q ⊗ₖ K) f := by
  have hn := score_nonneg (Matrix.PosSemidef.kronecker hq hk) f
  simp only [score,bil_tensor,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply,sub_mul,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,
    sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,← mul_sum] at hn
  rw [score,bil_tensor]
  exact sub_nonneg.mp hn

theorem score_tensor_le {Q : Table U} {K : Table X} (hq : Joint Q) (hk : K.PosSemidef)
    (f : U × X → ℝ) {c : ℝ} (h : ∀ i, score K (fun x => f (i,x)) ≤ c) :
    score (Q ⊗ₖ K) f ≤ c := by
  rw [score,bil_tensor]
  calc
    _ ≤ ∑ i, ∑ j, Q i j * c := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left ((bil_cross hk _ _).trans ?_) (hq.nonneg _ _)
      linarith [h i,h j]
    _ = _ := by simp only [← sum_mul,hq.mass,one_mul]

end Monitored.Exclusion
