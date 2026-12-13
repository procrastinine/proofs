import Gacs.SpinOperators

/-!
# Local adjoint effects from a circuit

Use the same expansion of products with signed disturbances as for
scalar readings. Here the value of a reading is an operator on the
whole input. A one-spin response has support on its spin in the
sense that two readings on different spins commute.
-/

open Finset
noncomputable section
namespace Gacs.LocalWeights.ArrayCircuit

variable {X E W : Type*} [DecidableEq X] [Fintype X] [AddCommGroup W] [Module ℝ W]
  {P : Footprints ℕ X} {a : ℕ → ℝ} (c : ArrayCircuit P a E W)
  (V : Type*) [CStarAlgebra V]

structure OperatorRead (n : ℕ) where
  globalRead : W →ₗ[ℝ] V
  effect : X → E → V
  product : ∀ v, globalRead (c.pack v) = Factors.ordered univ.toList (fun x => effect x (v x))
  unit : ∀ x, effect x (c.line x ∅ n) = 1
  self : ∀ x v, IsSelfAdjoint (effect x v)
  commute : ∀ x y, x ≠ y → ∀ v w, Commute (effect x v) (effect y w)
  M : ℝ
  one : 1 ≤ M
  bound : ∀ x v, c.size v ≤ c.K → ‖effect x v‖ ≤ M
  cost : ∀ i, |a i| * M ^ (P.F i).card ≤ P.b i

namespace OperatorRead
variable {c V} {n : ℕ} (d : c.OperatorRead V n)

def factors : SpinFactors P a V where
  q x A := d.effect x (c.line x A n)
  M := d.M
  unit := d.unit
  ignore x A B h := by rw [c.line_ignore x A B n h]
  self x _ := d.self x _
  commute x y h _ _ := d.commute x y h _ _
  one := d.one
  bound x A := d.bound x _ (c.line_bound x A n)
  cost := d.cost

theorem value : d.globalRead (c.run n) = Z d.factors.weight (range n) := by
  rw [c.expansion,map_sum,Z_eq]
  refine sum_congr rfl ?_
  intro A _
  rw [map_smul,d.product]
  rfl

theorem equal_away (e : c.OperatorRead V n) {x : X}
    (h : ∀ y, y ≠ x → d.effect y = e.effect y) (A : Finset ℕ)
    (ha : ∀ i ∈ A, x ∉ P.F i) :
    d.factors.weight A = e.factors.weight A := by
  have he : (fun y => d.factors.q y A) = fun y => e.factors.q y A := by
    funext y
    by_cases hy : y = x
    · rw [hy,d.factors.absent x A ha,e.factors.absent x A ha]
    · simp [factors,h y hy]
  rw [SpinFactors.weight,SpinFactors.weight,he]

variable [Nontrivial V] [PartialOrder V] [StarOrderedRing V]

theorem positive : 0 ≤ d.globalRead (c.run n) := by
  rw [d.value]
  exact (d.factors.operator.controlled _).1

theorem lower : (∏ i ∈ range n, (1 - P.r i)) • (1 : V) ≤ d.globalRead (c.run n) := by
  rw [d.value]
  exact d.factors.operator.lower (range n)

def tilt {R : Type*} [Fintype R] (N : R → V) (bad : R → Finset X)
    {z : ℝ} (hz : 0 < z) (hp : ∀ r, 0 ≤ N r) (read : Finset X → c.OperatorRead V n)
    (he : ∀ s x y, x ∉ s → y ≠ x → (read (insert x s)).effect y = (read s).effect y)
    (hval : ∀ s, (read s).globalRead (c.run n) = ∑ r, z ^ (s ∩ bad r).card • N r) :
    Tilt P N bad z where
  positive := hp
  pos := hz
  L := range n
  terms := fun s => (read s).factors.weight
  control := fun s => (read s).factors.operator
  change s x A hx := (read _).equal_away (read _) (x := x) (fun y => he s x y hx) A
  moment s := (read s).value.symm.trans (hval s)

end OperatorRead
end Gacs.LocalWeights.ArrayCircuit
