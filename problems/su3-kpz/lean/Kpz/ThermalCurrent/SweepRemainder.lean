import Kpz.ThermalCurrent.OrderedSweep

/-!
# A remainder estimate with one partial trace

The untraced error is propagated through a unitary. Its first-order
approximation therefore costs at most the square of the number of
sites. In the traced expansion we propagate only that first-order
error, always at a fresh site. The trace gain is needed just once.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

namespace OrderedSweep

variable {R : Gate α d} {X : Joint α d n} {Y : Fin n → Joint α d n}
    {δ b C : ℝ}

theorem next_delta {i : Fin n} {S : Finset (Fin n)} (hi : ∀ j ∈ S, i < j) :
    pass R X (insert i S) = pass R X S + vertexDelta R i (pass R X S) := by
  rw [next _ _ hi, vertexDelta_apply, add_sub_cancel]

theorem next_error {i : Fin n} {S : Finset (Fin n)} (hi : ∀ j ∈ S, i < j) :
    pass R X (insert i S) - X =
      (R.Rg i)ᴴ * (pass R X S - X) * R.Rg i + vertexDelta R i X := by
  rw [next _ _ hi, vertexDelta_apply, Matrix.mul_sub, Matrix.sub_mul]
  abel

variable [Nonempty α] [NeZero d]

/-- Unitarity bounds the total spin change by the sum of its local costs. -/
theorem first_bound (h : ∀ i, ‖vertexDelta R i X‖ ≤ δ*b) (S : Finset (Fin n)) :
    ‖pass R X S - X‖ ≤ S.card * (δ*b) := by
  induction S using Finset.induction_on_min with
  | empty => simp [empty]
  | insert i S hi ih =>
    rw [next_error hi, card_insert_of_notMem (fun h => (hi i h).false),
      Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    refine (norm_add_le ..).trans (add_le_add ?_ (h _))
    refine (norm_mul_le ..).trans ?_
    rw [norm_unitary (R.Rg_unitary i).1, mul_one]
    refine (norm_mul_le ..).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose, norm_unitary (R.Rg_unitary i).1, one_mul]
    exact ih

/-- The remainder before taking the register trace. -/
def linearError (R : Gate α d) (X : Joint α d n) (Y : Fin n → Joint α d n)
    (S : Finset (Fin n)) := pass R X S - X - ∑ j ∈ S, Y j

omit [Nonempty α] [NeZero d] in
theorem next_linear {i : Fin n} {S : Finset (Fin n)} (hi : ∀ j ∈ S, i < j) :
    linearError R X Y (insert i S) = linearError R X Y S +
      (vertexDelta R i (pass R X S - X) + (vertexDelta R i X - Y i)) := by
  rw [linearError, linearError, next_delta hi, map_sub,
    sum_insert (fun h => (hi i h).false)]
  abel

variable (hδ : 0 ≤ δ) (hb : 0 ≤ b)
    (h : ∀ i, ‖vertexDelta R i X‖ ≤ δ*b)
    (hv : ∀ (i : Fin n) (M : Joint α d n), ‖vertexDelta R i M‖ ≤ δ*‖M‖)
    (hy : ∀ i, ‖vertexDelta R i X - Y i‖ ≤ δ^2*b)

include hδ hb h hv hy

theorem linear_bound (S : Finset (Fin n)) :
    ‖linearError R X Y S‖ ≤ (S.card:ℝ)^2 * (δ^2*b) := by
  induction S using Finset.induction_on_min with
  | empty => simp [linearError, empty]
  | insert i S hi ih =>
    rw [next_linear hi, card_insert_of_notMem (fun h => (hi i h).false),
      Nat.cast_add, Nat.cast_one]
    have ha := (hv i _).trans (mul_le_mul_of_nonneg_left (first_bound h S) hδ)
    refine (norm_add_le ..).trans ((add_le_add ih
      ((norm_add_le ..).trans (add_le_add ha (hy _)))).trans ?_)
    nlinarith only [show 0 ≤ (S.card:ℝ) * (δ^2*b) by positivity]

/-- Subtract the exact first differences and their ordered interaction
with the linear term at each later site. -/
def mixedError (R : Gate α d) (X : Joint α d n) (Y : Fin n → Joint α d n)
    (S : Finset (Fin n)) :=
  pass R X S - X - (∑ i ∈ S, vertexDelta R i X) - pairs R Y S

omit hδ hb h hv hy [Nonempty α] [NeZero d] in
theorem next_mixed {i : Fin n} {S : Finset (Fin n)} (hi : ∀ j ∈ S, i < j) :
    mixedError R X Y (insert i S) = mixedError R X Y S +
      vertexDelta R i (linearError R X Y S) := by
  rw [mixedError, mixedError, next_delta hi, pairs_next _ _ hi, linearError,
    map_sub, map_sub, sum_insert (fun h => (hi i h).false)]
  abel

theorem traced_bound (hC : 0 ≤ C) (hx : ∀ i, VertexOff V i X)
    (ho : ∀ i j, i ≠ j → VertexOff V i (Y j))
    (ht : ∀ i (M : Joint α d n), VertexOff V i M → ‖ptrA (vertexDelta R i M)‖ ≤ C*‖M‖)
    (S : Finset (Fin n)) :
    ‖ptrA (mixedError R X Y S)‖ ≤ (S.card:ℝ)^3 * C * (δ^2*b) := by
  induction S using Finset.induction_on_min with
  | empty => simp [mixedError, pairs, empty, ← ptrAL_apply]
  | insert i S hi ih =>
    have hn : i ∉ S := fun h => (hi i h).false
    have he : VertexOff V i (linearError R X Y S) :=
      ((outside _ _ S (hx i) hn).sub (hx i)).sub
        (VertexOff.sum fun j hj => ho i j (hi j hj).ne)
    rw [next_mixed hi, ← ptrAL_apply, map_add, ptrAL_apply, ptrAL_apply,
      card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one]
    have ha := (ht _ _ he).trans (mul_le_mul_of_nonneg_left
      (linear_bound hδ hb h hv hy S) hC)
    refine (norm_add_le ..).trans ((add_le_add ih ha).trans ?_)
    nlinarith only [show 0 ≤ (2*(S.card:ℝ)^2+3*(S.card:ℝ)+1) * C * (δ^2*b)
      by positivity]

end OrderedSweep

end Kpz.ThermalCurrent
