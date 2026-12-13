module

public import Quench.Three.Contour.Log

/-!
# Exponential and linear factors of a holomorphic function

Repeated roots are allowed. Factoring into individual linear terms
makes the corrections from changing logarithms additive, with no
multiplicity conventions needed in the pairing.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Complex
namespace Quench.Potts.Contour

open Set

inductive Atom (U : Set ℂ)
  | unit (u : ℂ → ℂ) (hu : AnalyticOnNhd ℂ u U)
  | root (a : ℂ) (ha : a ∈ U)

variable {U : Set ℂ} {z : ℂ}

namespace Atom

def value : Atom U → ℂ → ℂ
  | unit u _ => fun z => exp (u z)
  | root a _ => fun z => z-a

def anchor : Atom U → ℂ
  | unit _ _ => 0
  | root a _ => a

def principal : Atom U → ℂ → ℂ
  | unit u _ => u
  | root a _ => fun z => log (z-a)

def branch : Atom U → ℂ → ℂ → ℂ
  | unit u _ => fun _ => u
  | root a _ => fun z w => log (z-a) + log ((w-a)/(z-a))

theorem value_analytic (A : Atom U) : AnalyticOnNhd ℂ A.value U := by
  cases A with
  | unit u hu => exact fun _ h => (hu _ h).cexp
  | root a _ => exact fun _ _ => analyticAt_id.sub analyticAt_const

theorem exp_principal (A : Atom U) (h : A.value z ≠ 0) :
    exp (A.principal z) = A.value z := by
  cases A with
  | unit => rfl
  | root => exact exp_log h

theorem branch_eq (A : Atom U) (h : A.value z ≠ 0) :
    A.branch z z = A.principal z := by
  cases A with
  | unit => rfl
  | root a _ =>
    change z-a ≠ 0 at h
    simp [branch,principal,div_self h]

theorem branch_lifts (A : Atom U) (hz : z ∈ U) (h : A.value z ≠ 0) :
    BranchAt A.value (A.branch z) z := by
  cases A with
  | unit u hu => exact ⟨(hu _ hz).differentiableAt,.of_forall fun _ => rfl⟩
  | root a ha =>
    exact BranchAt.of_value ((value_analytic (root a ha) _ hz).differentiableAt) (exp_log h)

theorem branch_change (A : Atom U) (z w : ℂ)
    (h : A.branch z w ≠ A.principal w) : A.anchor ∈ U ∧ A.value A.anchor = 0 := by
  cases A with
  | unit => exact (h rfl).elim
  | root a ha => exact ⟨ha,sub_self a⟩

end Atom

structure Factors (U : Set ℂ) (f : ℂ → ℂ) where
  index : Type
  finite : Fintype index
  entry : index → Atom U
  eq : ∀ z ∈ U, (∏ i, (entry i).value z) = f z

attribute [instance] Factors.finite

namespace Factors

variable {f : ℂ → ℂ}

theorem regular (F : Factors U f) (hz : z ∈ U) (h : f z ≠ 0) (i : F.index) :
    (F.entry i).value z ≠ 0 := by
  rw [← F.eq _ hz] at h
  exact (Finset.prod_ne_zero_iff.mp h) i (mem_univ _)

theorem vanishes (F : Factors U f) (hz : z ∈ U) {i : F.index}
    (h : (F.entry i).value z = 0) : f z = 0 := by
  rw [← F.eq _ hz]
  exact Finset.prod_eq_zero (mem_univ i) h

theorem change_anchor (F : Factors U f) (z w : ℂ) {i : F.index}
    (h : (F.entry i).branch z w ≠ (F.entry i).principal w) :
    (F.entry i).anchor ∈ U ∧ f (F.entry i).anchor = 0 := by
  obtain ⟨hu,he⟩ := (F.entry i).branch_change z w h
  exact ⟨hu,F.vanishes hu he⟩

def logValue (F : Factors U f) (z : ℂ) := ∑ i, (F.entry i).principal z

def logBranch (F : Factors U f) (z w : ℂ) := ∑ i, (F.entry i).branch z w

theorem exp_logValue (F : Factors U f) (hz : z ∈ U) (h : f z ≠ 0) :
    exp (F.logValue z) = f z := by
  rw [logValue, exp_sum, ← F.eq _ hz]
  exact prod_congr rfl fun i _ => (F.entry i).exp_principal (F.regular hz h i)

theorem logBranch_eq (F : Factors U f) (hz : z ∈ U) (h : f z ≠ 0) :
    F.logBranch z z = F.logValue z :=
  sum_congr rfl fun i _ => (F.entry i).branch_eq (F.regular hz h i)

theorem logBranch_lifts (F : Factors U f) (hu : IsOpen U) (hz : z ∈ U) (h : f z ≠ 0) :
    BranchAt f (F.logBranch z) z := by
  have he (i : F.index) := (F.entry i).branch_lifts hz (F.regular hz h i)
  refine ⟨DifferentiableAt.fun_sum fun i _ => (he i).diff,?_⟩
  filter_upwards [hu.mem_nhds hz,eventually_all.mpr (fun i => (he i).lifts)] with w hw hh
  rw [logBranch,exp_sum,← F.eq _ hw]
  exact prod_congr rfl fun i _ => hh i

end Factors

end Quench.Potts.Contour
end
