module

public import Quench.Three.Contour.PairDeriv

/-!
# Sums over a finite symmetric graph

In a logarithmic pairing a factor interacts with all the functions
at its neighbors. Symmetry is the only graph assumption needed for
the derivative and the cancellation of branch changes.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Complex
namespace Quench.Potts.Contour

structure Bonds (ι : Type*) where
  neighbors : ι → Finset ι
  symmetric : ∀ i j, j ∈ neighbors i ↔ i ∈ neighbors j

namespace Bonds

variable {ι : Type*} (S : Bonds ι)

def around (A : ι → ℂ) (i : ι) := ∑ j ∈ S.neighbors i, A j

def product (f : ι → ℂ → ℂ) (i : ι) (z : ℂ) := ∏ j ∈ S.neighbors i, f j z

def ZeroRule (U : Set ℂ) (f g : ι → ℂ → ℂ) :=
  ∀ i z, z ∈ U → f i z = 0 → S.product g i z = 1

variable {S} {f g : ι → ℂ → ℂ} {U : Set ℂ} {z : ℂ} {i j : ι}

theorem ZeroRule.separate (h : S.ZeroRule U f g) (hj : j ∈ S.neighbors i) :
    ∀ z ∈ U, f i z = 0 → g j z ≠ 0 := by
  intro z hz hf
  have h₁ : S.product g i z ≠ 0 := (h i z hz hf).trans_ne one_ne_zero
  exact (prod_ne_zero_iff.mp h₁) j hj

variable (S)

theorem around_add (A B : ι → ℂ) : S.around (A+B) = S.around A + S.around B := by
  ext i : 1
  simp only [around,Pi.add_apply,sum_add_distrib]

theorem around_sub (A B : ι → ℂ) : S.around (A-B) = S.around A - S.around B := by
  ext i : 1
  simp only [around,Pi.sub_apply,sum_sub_distrib]

theorem exp_around {A : ι → ℂ} (ha : ∀ j ∈ S.neighbors i, exp (A j) = f j z) :
    exp (S.around A i) = S.product f i z := by
  rw [around,exp_sum,product]
  exact prod_congr rfl ha

variable [Fintype ι]

theorem reorder {M : Type*} [AddCommMonoid M] (F : ι → ι → M) :
    (∑ i, ∑ j ∈ S.neighbors i, F i j) = ∑ j, ∑ i ∈ S.neighbors j, F i j := by
  classical
  have he (i : ι) : S.neighbors i = univ.filter (fun j => j ∈ S.neighbors i) := by
    ext
    simp
  simp_rw [show ∀ i, (∑ j ∈ S.neighbors i, F i j) =
      ∑ j, if j ∈ S.neighbors i then F i j else 0 from fun i =>
      by rw [← sum_filter, ← he]]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by
    simp_rw [fun i => (S.symmetric i j)]
    rw [← sum_filter, ← he]

def dot (A B : ι → ℂ) := ∑ i, A i * S.around B i

theorem dot_eq (A B : ι → ℂ) :
    S.dot A B = ∑ i, ∑ j ∈ S.neighbors i, A i * B j := by
  simp only [dot,around,mul_sum]

theorem dot_comm (A B : ι → ℂ) : S.dot A B = S.dot B A := by
  rw [dot_eq,dot_eq,S.reorder]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem dot_sub_left (A B C : ι → ℂ) : S.dot (A-B) C = S.dot A C - S.dot B C := by
  simp only [dot,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem dot_sub_right (A B C : ι → ℂ) : S.dot A (B-C) = S.dot A B - S.dot A C := by
  simp only [dot,around_sub,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem dot_add_left (A B C : ι → ℂ) : S.dot (A+B) C = S.dot A C + S.dot B C := by
  simp only [dot,Pi.add_apply,add_mul,sum_add_distrib]

theorem dot_change {A B A' B' : ι → ℂ} (ha : ∀ i, exp (A i) = exp (A' i))
    (hb : ∀ i, exp (B i) = exp (B' i)) :
    res (S.dot (A-A') (B-B')) = 0 := by
  rw [dot_eq,map_sum]
  refine sum_eq_zero fun i _ => ?_
  rw [map_sum]
  exact sum_eq_zero fun j _ => res_change (ha i) (hb j)

theorem branch_around {A : ι → ℂ → ℂ} (h : ∀ j, BranchAt (f j) (A j) z) (i : ι) :
    BranchAt (S.product f i) (fun w => S.around (fun j => A j w) i) z := by
  refine ⟨DifferentiableAt.fun_sum fun j _ => (h j).diff,?_⟩
  filter_upwards [eventually_all.mpr fun j => (h j).lifts] with w hw
  exact S.exp_around fun j _ => hw j

omit [Fintype ι] in
theorem deriv_around {A : ι → ℂ → ℂ} (h : ∀ j, DifferentiableAt ℂ (A j) z) (i : ι) :
    deriv (fun w => S.around (fun j => A j w) i) z = S.around (fun j => deriv (A j) z) i :=
  deriv_fun_sum (A := A) fun j _ => h j

theorem deriv_dot {A B : ι → ℂ → ℂ} (ha : ∀ i, DifferentiableAt ℂ (A i) z)
    (hb : ∀ i, DifferentiableAt ℂ (B i) z) :
    HasDerivAt (fun w => S.dot (fun i => A i w) (fun i => B i w))
      (S.dot (fun i => deriv (A i) z) (fun i => B i z) +
      S.dot (fun i => A i z) (fun i => deriv (B i) z)) z := by
  simp only [dot_eq,← sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    (ha i).hasDerivAt.mul (hb j).hasDerivAt

end Bonds

end Quench.Potts.Contour
end
