module

public import Mbl.TraceBasis.Refinement
public import Mbl.TraceBasis.Distance
public import Mathlib.Topology.MetricSpace.Completion

/-!
# The trace completion of a sequence of block decompositions

Each level is a finite matrix field. Adjacent levels are related by
measure-preserving splitting and compression. We compare two bases by
lifting them to any common level and then averaging with normalized
trace. This defines the pseudometric whose completion identifies
equal bases, including equality almost everywhere.
-/

@[expose] public section

noncomputable section

namespace Mbl.TraceBasis

open Filter UniformSpace
open scoped Topology

/-- A sequence of successively enlarged finite blocks with
compatible compressed measurements. -/
structure Tower where
  layer : ℕ → Layer
  step : ∀ n, Refinement (layer n) (layer (n+1))

namespace Tower

variable (T : Tower) {m n k : ℕ}

/-- Mean defect at level n. -/
def e (n : ℕ) : ℝ := (T.layer n).defect

lemma nonneg (n : ℕ) : 0 ≤ T.e n := (T.layer n).defect_nonneg

theorem antitone : Antitone T.e := antitone_nat_of_succ_le fun n => (T.step n).defect

/-- Inclusion into a later layer, by repeated block diagonal sums. -/
def carry (h : m ≤ n) (U : Field (T.layer m)) : Field (T.layer n) :=
  Nat.leRecOn (motive := fun i => Field (T.layer i)) h
    (fun {i} => (T.step i).lift) U

lemma carry_self (U : Field (T.layer m)) : T.carry le_rfl U = U := by
  rw [carry, Nat.leRecOn_self]

lemma carry_add (h : m ≤ n) (U : Field (T.layer m)) :
    T.carry (Nat.le_succ_of_le h) U = (T.step n).lift (T.carry h U) :=
  Nat.leRecOn_succ (motive := fun i => Field (T.layer i)) (next := fun {i} => (T.step i).lift) h U

lemma carry_trans (h : m ≤ n) (h' : n ≤ k) (U : Field (T.layer m)) :
    T.carry (h.trans h') U = T.carry h' (T.carry h U) :=
  Nat.leRecOn_trans (motive := fun i => Field (T.layer i))
    (next := fun {i} => (T.step i).lift) h h' U

lemma carry_square (h : m ≤ n) (U V : Field (T.layer m)) :
    (T.carry h U).square (T.carry h V) = U.square V := by
  induction n, h using Nat.le_induction with
  | base => rw [carry_self, carry_self]
  | succ n h ih => rw [carry_add _ h, carry_add _ h, Refinement.square, ih]

lemma carry_error (h : m ≤ n) (U : Field (T.layer m)) :
    (T.carry h U).error = U.error := by
  induction n, h using Nat.le_induction with
  | base => rw [carry_self]
  | succ n h ih => rw [carry_add _ h, Refinement.error, ih]

/-- An element of the union before identifying equivalent bases. -/
structure Local where
  level : ℕ
  basis : Field (T.layer level)

namespace Local

variable {T}

def view (x : Local T) (h : x.level ≤ n) := T.carry h x.basis

def sep (x y : Local T) : ℝ := Real.sqrt
  ((x.view (le_max_left _ y.level)).square (y.view (le_max_right x.level _)))

/-- The same distance is obtained at every common level. -/
lemma common (x y : Local T) (hx : x.level ≤ n) (hy : y.level ≤ n) :
    x.sep y = Real.sqrt ((x.view hx).square (y.view hy)) := by
  have h := max_le hx hy
  unfold sep view
  rw [T.carry_trans (le_max_left _ _) h, T.carry_trans (le_max_right _ _) h,
    T.carry_square]

instance : PseudoMetricSpace (Local T) where
  dist := sep
  dist_self x := by
    rw [common x x le_rfl le_rfl, Field.square_self, Real.sqrt_zero]
  dist_comm x y := by
    rw [common x y (le_max_left _ _) (le_max_right _ _),
      common y x (le_max_right _ _) (le_max_left _ _), Field.square_comm]
  dist_triangle x y z := by
    let p := max (max x.level y.level) z.level
    have hx : x.level ≤ p := by unfold p; omega
    have hy : y.level ≤ p := by unfold p; omega
    have hz : z.level ≤ p := le_max_right _ _
    rw [common x z hx hz, common x y hx hy, common y z hy hz]
    exact Field.square_triangle _ _ _

/-- The root mean square error in the direct union. -/
def mistake (x : Local T) : ℝ := Real.sqrt x.basis.error

lemma triangle (x y : Local T) : x.mistake ≤ y.mistake + dist x y := by
  let p := max x.level y.level
  have hx : x.level ≤ p := le_max_left _ _
  have hy : y.level ≤ p := le_max_right _ _
  have h := Field.error_triangle (x.view hx) (y.view hy)
  simp only [view, carry_error] at h
  exact h

lemma lipschitz : LipschitzWith 1 (mistake (T := T)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
  have h := y.triangle x
  rw [dist_comm] at h
  exact ⟨by linarith, by linarith [x.triangle y]⟩

end Local

/-- Completion for the normalized trace distance. -/
abbrev Limit := Completion (Local T)

/-- Regard a measurable finite basis as a point of the completion. -/
def point (U : Field (T.layer m)) : T.Limit := (⟨m, U⟩ : Local T)

theorem point_distance (U V : Field (T.layer m)) :
    dist (T.point U) (T.point V) = Real.sqrt (U.square V) := by
  rw [point, point, Completion.dist_eq]
  change Local.sep _ _ = _
  rw [Local.common _ _ (n := m) le_rfl le_rfl]
  simp only [Local.view, carry_self]

theorem point_square (U V : Field (T.layer m)) :
    dist (T.point U) (T.point V) ^ 2 = U.square V := by
  rw [point_distance, Real.sq_sqrt (U.square_nonneg V)]

theorem point_carry (h : m ≤ n) (U : Field (T.layer m)) :
    T.point (T.carry h U) = T.point U := by
  apply dist_eq_zero.mp
  rw [point, point, Completion.dist_eq]
  change Local.sep _ _ = _
  rw [Local.common _ _ (n := n) le_rfl h]
  simp only [Local.view, carry_self, Field.square_self, Real.sqrt_zero]

end Tower

end Mbl.TraceBasis
