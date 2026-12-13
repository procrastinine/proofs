module

public import Quench.Three.Contour.Action

/-!
# The invariant attached to a finite difference equation

Each active vertex has product of its translates equal to one minus
the product at its neighbors. The other vertices have reciprocal
translates. A chart specifies a rectangle where both the fields and
one translate have finite factorizations satisfying the zero rule.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Complex
namespace Quench.Potts.Contour

open Set

structure Recurrence (ι : Type*) where
  graph : Bonds ι
  active : Finset ι
  shift : ℂ
  field : ι → ℂ → ℂ

namespace Recurrence

variable {ι : Type*} (R : Recurrence ι)

def minus (i : ι) (z : ℂ) := R.field i (z + R.shift)

def plus (i : ι) (z : ℂ) := R.field i (z - R.shift)

def X := R.graph.product R.field

def Regular (z : ℂ) :=
  ∀ i, R.field i z ≠ 0 ∧ R.plus i z ≠ 0 ∧ R.minus i z ≠ 0

structure Logs (z : ℂ) (A P M : ι → ℂ) : Prop where
  center : ∀ i, exp (A i) = R.field i z
  plus : ∀ i, exp (P i) = R.plus i z
  minus : ∀ i, exp (M i) = R.minus i z
  idle : ∀ i ∉ R.active, P i + M i = 0

theorem Logs.regular {R : Recurrence ι} {z : ℂ} {A P M : ι → ℂ}
    (h : R.Logs z A P M) : R.Regular z :=
  fun i => ⟨h.center i ▸ exp_ne_zero _,h.plus i ▸ exp_ne_zero _,h.minus i ▸ exp_ne_zero _⟩

structure Chart where
  U : Set ℂ
  rect : Rectangular U
  base : ℂ
  mem : base ∈ U
  F : ∀ i, Factors U (R.field i)
  G : ∀ i, Factors U (R.minus i)
  left : R.graph.ZeroRule U R.field R.minus
  right : R.graph.ZeroRule U R.minus R.field
  relation : ∀ z ∈ U, z - R.shift ∈ U → ∀ i ∈ R.active,
    R.plus i z * R.minus i z = 1 - R.X i z
  reciprocal : ∀ z ∈ U, z - R.shift ∈ U → ∀ i ∉ R.active,
    R.plus i z * R.minus i z = 1

def terms (z : ℂ) (A P M : ι → ℂ) :=
  ∑ i ∈ R.active, J (R.X i z) (P i + M i) (R.graph.around A i)

namespace Chart

variable {R : Recurrence ι} (H : R.Chart) {z : ℂ} {A P M : ι → ℂ}

def overlap : Set ℂ := {z | z ∈ H.U ∧ z - R.shift ∈ H.U}

theorem open_overlap : IsOpen H.overlap :=
  H.rect.opens.inter (H.rect.opens.preimage (continuous_id.sub (continuous_const (y := R.shift))))

theorem convex_inter_shift {U : Set ℂ} (hu : Convex ℝ U) (d : ℂ) :
    Convex ℝ {z | z ∈ U ∧ z - d ∈ U} := by
  intro x hx y hy a b ha hb he
  refine ⟨hu hx.1 hy.1 ha hb he,?_⟩
  have h := hu hx.2 hy.2 ha hb he
  rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,he,one_smul] at h
  exact h

theorem convex_overlap : Convex ℝ H.overlap :=
  convex_inter_shift H.rect.convex R.shift

theorem exp_terms (hz : z ∈ H.overlap) (h : R.Logs z A P M) (i : ι) (hi : i ∈ R.active) :
    exp (P i + M i) = 1-R.X i z ∧ exp (R.graph.around A i) = R.X i z := by
  refine ⟨?_, R.graph.exp_around (f := R.field) (z := z) fun j _ => h.center j⟩
  rw [exp_add,h.plus,h.minus,H.relation z hz.1 hz.2 i hi]

theorem exp_positive (h : R.Logs z A P M) (i : ι) : exp (A i) = R.minus i (z-R.shift) := by
  rw [minus,sub_add_cancel,h.center]

variable [Fintype ι]

def action (z : ℂ) (A B : ι → ℂ) := R.graph.action H.F H.G H.base z A B

def value (z : ℂ) (A P M : ι → ℂ) :=
  R.terms z A P M - res (R.graph.dot M A) - H.action (z - R.shift) P A + H.action z A M

theorem action_deriv (hz : z ∈ H.U) {A B : ι → ℂ → ℂ}
    (ha : ∀ i, BranchAt (R.field i) (A i) z)
    (hb : ∀ i, BranchAt (R.minus i) (B i) z) :
    HasLocalDeriv (fun w => H.action w (fun i => A i w) (fun i => B i w))
      (R.graph.dot (fun i => A i z) (fun i => deriv (B i) z)) z :=
  R.graph.action_deriv H.F H.G H.rect H.mem hz H.left H.right ha hb

end Chart

end Recurrence

end Quench.Potts.Contour
end
