import Kpz.Fluctuation.TestAlgebra
import Kpz.Fluctuation.WaveOrdering

/-!
# Operators commuting with field tests

The test multipliers commute and are closed under taking adjoints.
Their commutant is a closed star algebra. A multiplier in this
algebra is determined by its value on the constant function.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open Kpz.Transport Kpz.Fibre Kpz.Profile.Cut Kpz.ZeroMomentum

variable {q : Mat (Fin d)} {b : ℕ → ℤ} {t : ℝ} {X Y : ℕ → Hs d}

open UniformSpace

open Kpz.ModeExclusion.Quantum

variable {Z : ℕ → Hs d} {F : Window d L}

abbrev Operator (d : ℕ) [NeZero d] := Space d →L[ℂ] Space d

def unitVec (d : ℕ) [NeZero d] := realize d (vacuum d)

lemma test_ext {E : Type*} [TopologicalSpace E] [T2Space E] {f g : Space d → E}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x : TestSeq d, f (realize d x) = g (realize d x)) (v : Space d) :
    f v = g v := DenseRange.induction_on (realize_dense d) v (isClosed_eq hf hg) h

lemma operator_ext {A B : Operator d} (h : ∀ x, A (realize d x) = B (realize d x)) :
    A = B := ContinuousLinearMap.ext (test_ext A.continuous B.continuous h)

lemma multiplier_inner (x : TestSeq d) (v w : Space d) :
    ⟪multiplier x v,w⟫_ℂ = ⟪v,multiplier (adj x) w⟫_ℂ := by
  refine DenseRange.induction_on (realize_dense d) v
    (isClosed_eq (by fun_prop) (by fun_prop)) fun y => ?_
  refine DenseRange.induction_on (realize_dense d) w
    (isClosed_eq (by fun_prop) (by fun_prop)) fun z => ?_
  rw [multiplier_test,multiplier_test,times_inner]

lemma multiplier_star (x : TestSeq d) : star (multiplier x) = multiplier (adj x) := by
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    multiplier_inner]

lemma operator_mul (A B : Operator d) (x : Space d) : (A*B) x = A (B x) := rfl

lemma multiplier_mul (x y : TestSeq d) : multiplier (times x y) = multiplier x * multiplier y := by
  apply operator_ext
  intro z
  rw [operator_mul,multiplier_test,multiplier_test,multiplier_test,times_assoc]

lemma multiplier_eq {x y : TestSeq d} (he : realize d x = realize d y) :
    multiplier x = multiplier y := by
  apply operator_ext
  intro z
  rw [multiplier_test,times_commute,← multiplier_test,he,multiplier_test,times_commute,
    multiplier_test]

lemma multiplier_commute (x y : TestSeq d) : multiplier x * multiplier y =
    multiplier y * multiplier x := by
  rw [← multiplier_mul,← multiplier_mul]
  exact multiplier_eq (times_commute _ _)

def observables (d : ℕ) [NeZero d] : StarSubalgebra ℂ (Operator d) :=
  StarSubalgebra.centralizer ℂ (Set.range (multiplier (d:=d)))

instance observables_closed (d : ℕ) [NeZero d] : IsClosed (observables d : Set (Operator d)) :=
  Set.isClosed_centralizer _

variable {A B : Operator d}

lemma mem_observables : A ∈ observables d ↔ ∀ x, multiplier x * A = A * multiplier x := by
  rw [observables,StarSubalgebra.mem_centralizer_iff]
  refine ⟨fun h x => (h _ (Set.mem_range_self x)).1,fun h _ ⟨x,hx⟩ => ?_⟩
  subst_vars
  rw [multiplier_star]
  exact ⟨h _,h _⟩

lemma test_observable (x : TestSeq d) : multiplier x ∈ observables d :=
  mem_observables.mpr (fun _ => multiplier_commute _ _)

lemma observable_test (ha : A ∈ observables d) (x : TestSeq d) :
    A (realize d x) = multiplier x (A (unitVec d)) := by
  rw [unitVec,← multiplier_vacuum x,← operator_mul,
    ← mem_observables.mp ha,operator_mul]

lemma observable_ext (ha : A ∈ observables d) (hb : B ∈ observables d)
    (he : A (unitVec d) = B (unitVec d)) : A = B := by
  apply operator_ext
  intro x
  rw [observable_test ha,observable_test hb,he]

lemma observable_of_test (h : ∀ x : TestSeq d,
    A (realize d x) = multiplier x (A (unitVec d))) : A ∈ observables d := by
  apply mem_observables.mpr
  intro x
  apply operator_ext
  intro y
  rw [operator_mul,operator_mul,h,multiplier_test,h,
    multiplier_mul,operator_mul]

end Kpz.Fluctuation
