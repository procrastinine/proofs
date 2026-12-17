import Kpz.ThermalCurrent.VertexLaurentTraceOut

/-!
# The second order term for a product

A first derivative is inserted against a centered matrix on the
fresh register. Its second trace moment is scalar in the generator
indices. The resulting mixed term is exactly the cross term of the
quadratic Casimir.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Profile
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent.Laurent

universe u

variable {I : Type u} {α β : I → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] [∀ i, Nonempty (β i)]
    {d N k l n m p : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Lax Kpz.ThermalTransport.Auxiliary

variable {B : ∀ i, Series (α i) d} {M : Exchange α β}
    {X Y Z : Family (Pair α β)} {ε : Scale I}

abbrev Homogeneous (B : ∀ i, Series (α i) d) (τ : Scale I) (k n : ℕ) :=
  @Expansion I α β _ _ _ _ d B τ (· = k) n

variable {τ : Scale I}

lemma Expansion.product (hx : Homogeneous B τ k n X) (hy : Homogeneous B τ l m Y) :
    Homogeneous B τ (k+l) (n+m) (X*Y) :=
  hx.mul hy fun _ _ h₁ h₂ => congrArg₂ Nat.add h₁ h₂

lemma Expansion.weaken (hx : Homogeneous B τ k n X) (hm : m ≤ n) :
    Homogeneous B τ k m X := hx.mono (fun _ => id) hm

structure Noise (τ : Scale I) (β : I → Type)
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] (N : ℕ) where
  F : Fin N → Family β
  μ : I → ℂ
  size : ∀ a, Bound τ 1 (F a)
  center : ∀ a, mean (F a) = 0
  covariance : ∀ a b, mean (F a * F b) = if a = b then μ + μ else 0
  skew : ∀ a, dagger (F a) = -F a
  real : ∀ i, conj (μ i) = μ i

structure Data (α : I → Type) (N : ℕ) where
  val : Family α
  grad : Fin N → Family α
  lap : Family α

namespace Data

def prod (P Q : Data α N) : Data α N where
  val := P.val * Q.val
  grad a := P.grad a * Q.val + P.val * Q.grad a
  lap := P.lap * Q.val + P.val * Q.lap +
    ∑ a, (P.grad a * Q.grad a + P.grad a * Q.grad a)

def adj (P : Data α N) : Data α N where
  val := dagger P.val
  grad a := -dagger (P.grad a)
  lap := dagger P.lap

end Data

namespace Noise

variable (J : Noise τ β N)

def first (P : Data α N) : Family (Pair α β) :=
  ∑ a, left β (P.grad a) * right α (J.F a)

def second (P : Data α N) : Family (Pair α β) :=
  J.μ • left β P.lap

lemma first_mul (P Q : Data α N) :
    J.first (P.prod Q) = J.first P * left β Q.val + left β P.val * J.first Q := by
  simp only [first,Data.prod,map_add,map_mul,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [add_mul,mul_assoc (left β (P.grad a)),(commute Q.val _).eq]
  simp only [mul_assoc]

lemma first_mean (P : Data α N) : expect (J.first P) = 0 := by
  simp only [first,map_sum,expect_left,expect_mean,J.center,zero_smul,mul_zero,sum_const_zero]

lemma first_pair (P Q : Data α N) :
    expect (J.first P * J.first Q) =
    J.μ • left β (∑ a, (P.grad a * Q.grad a + P.grad a * Q.grad a)) := by
  simp only [first,Finset.sum_mul,Finset.mul_sum,map_sum,commute_mul,expect_left,expect_mean]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single a]
  · rw [J.covariance,ite_eq_left rfl,add_smul,map_add,smul_add,mul_add,mul_smul_comm,mul_one]
  · intro b _ h
    simp [J.covariance,h]
  exact fun h => (h (mem_univ _)).elim

lemma second_mul (P Q : Data α N) :
    J.second (P.prod Q) = J.second P * left β Q.val + left β P.val * J.second Q +
      expect (J.first P * J.first Q) := by
  rw [J.first_pair]
  simp only [second,Data.prod,map_add,map_mul,smul_add,smul_mul_assoc,mul_smul_comm]

lemma first_adj (P : Data α N) : J.first P.adj = dagger (J.first P) := by
  have aux (f : Fin N → Family (Pair α β)) :
      dagger (∑ a, f a) = ∑ a, dagger (f a) := by
    ext1 i
    simp only [dagger,Finset.sum_apply,conjTranspose_sum]
  rw [first,first,aux]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Data.adj,map_neg,neg_mul,dagger_mul,right_star,left_star,J.skew]
  rw [(commute ..).eq]

lemma second_adj (P : Data α N) : J.second P.adj = dagger (J.second P) := by
  have aux (X : Family (Pair α β)) : dagger (J.μ • X) = J.μ • dagger X := by
    ext1 i
    change (J.μ i • X i)ᴴ = J.μ i • (X i)ᴴ
    rw [conjTranspose_smul,show star (J.μ i) = J.μ i from J.real i]
  rw [second,second,aux,left_star]
  rfl

end Noise

end Kpz.ThermalCurrent.Laurent
