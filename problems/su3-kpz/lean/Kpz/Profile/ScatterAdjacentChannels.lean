import Kpz.Profile.ScatterAdjacentGates

/-!
# The fusion identity on the infinite tracial Hilbert space

Every finite-interval channel of the endpoint gate is a convex
combination of the two product channels. The left-half-line property
of real rows then gives equality of bounded operators.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily Kpz.Rows Kpz.Rows.Gate Kpz.Setting

namespace Kpz.Profile.Scatter.RectangleModule

variable {ι κ μ ν σ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype μ] [DecidableEq μ] [Nonempty μ]
  [Fintype ν] [DecidableEq ν] [Nonempty ν] [Fintype σ] [DecidableEq σ] [Nonempty σ]
  {d n a s r : ℕ} [NeZero d] (R : RectangleModule ι d a s)
  (S : Kpz.LaxFamily.Setting n d) (hS : IsDefiningSU S)
  (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)
  (A : RectangleModule κ d a (s+1)) (B : RectangleModule μ d a (s-1))
  (C : RectangleModule ν d (a+1) s) (D : RectangleModule σ d (a-1) s)

lemma channel_entry (X : Matrix (ι × Fin d) (ι × Fin d) ℂ)
    (Y : Matrix (Cfg d r) (Cfg d r) ℂ) (i j : Cfg d r) :
    TcOf X Y i j = tauA (blkM ((UgOf X)ᴴ * siteHom ι (Cfg d r) Y * UgOf X) i j) := rfl

set_option maxHeartbeats 1100000 in
theorem adjacent_channel (u : ℝ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    (R.pairedAsGate ha₀ ha hs u 1 (by simp)).TcU Y =
      (1-(verticalWeight d a s:ℂ)) •
        (B.extendedGate S hS ha.le (by omega) u).TcU
          ((A.extendedGate S hS ha.le (by omega) u).TcU Y) +
      (verticalWeight d a s:ℂ) •
        (D.extendedGate S hS (by omega) (by omega) u).TcU
          ((C.extendedGate S hS (by omega) (by omega) u).TcU Y) := by
  rw [composite_channel, composite_channel]
  change TcOf (R.pairedAsGate ha₀ ha hs u 1 (by simp)).R Y = _
  rw [R.endpoint_gate, tensor_gate (a := a) (s := s) S hS A B _ _ _ _ (by omega) (by omega),
    tensor_gate (a := a) (s := s) S hS C D _ _ _ _ (by omega) (by omega)]
  apply Matrix.ext
  intro i j
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    channel_entry, channel_entry, channel_entry]
  let c := (pairDen (halfWidth a s) u 1:ℂ)⁻¹
  exact R.adjacent_trace ha₀ ha hs A B C D
    (((A.tensorPencil B).matches_parameter R.adjacentPencil (u:ℂ) c).channel Y i j)
    (((C.tensorPencil D).matches_parameter R.adjacentPencil (u:ℂ) c).channel Y i j)

set_option maxHeartbeats 900000 in
theorem adjacent_rows (u : ℝ) :
    (R.pairedAsGate ha₀ ha hs u 1 (by simp)).Trow =
      (1-(verticalWeight d a s:ℂ)) •
        ((B.extendedGate S hS ha.le (by omega) u).Trow *
          (A.extendedGate S hS ha.le (by omega) u).Trow) +
      (verticalWeight d a s:ℂ) •
        ((D.extendedGate S hS (by omega) (by omega) u).Trow *
          (C.extendedGate S hS (by omega) (by omega) u).Trow) := by
  refine row_eq_of_interval fun p r x hx => ?_
  simp only [add_apply, smul_apply, mul_apply_eq_comp, toMat_add, toMat_smul]
  rw [Gate.toMat_Trow _ hx, Gate.toMat_Trow _ (Gate.Trow_mem_Iic _ hx),
    Gate.toMat_Trow _ hx, Gate.toMat_Trow _ (Gate.Trow_mem_Iic _ hx), Gate.toMat_Trow _ hx]
  exact R.adjacent_channel S hS ha₀ ha hs A B C D u _

end Kpz.Profile.Scatter.RectangleModule
