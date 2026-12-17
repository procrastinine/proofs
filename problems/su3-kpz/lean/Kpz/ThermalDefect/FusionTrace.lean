import Kpz.ThermalDefect.PairPolynomial

/-!
# A simultaneous trace identity for all complex spectral parameters

The change of register for two equal rectangles is independent of
the centre. The same limiting argument therefore works for a tuple
indexed by the entire complex plane.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter
open scoped Matrix.Norms.Operator ContDiff Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalDefect

variable {d n : ℕ} [NeZero d] {ι κ μ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]
  {X : Term ι d} {Y : Term κ d} {Z : Term μ d}



open Kpz.Profile Kpz.Profile.Scatter
variable {ν σ : Type} [Fintype ν] [DecidableEq ν] [Fintype σ] [DecidableEq σ]
  {a s b m : ℕ}

open Kpz.ThermalState.Fusion

namespace Slots

variable [Nonempty ι] [Nonempty κ] [Nonempty μ] [Nonempty ν] [Nonempty σ]
    {c r : ℕ}



omit [NeZero d] [Nonempty ι] in
lemma change_back {J : Mat ι} {X Y : Term ι d} (hj : IsUnit J) (h : Wire J X Y) :
    Wire (Ring.inverse J) Y X := by
  let L := auxHom ι (Fin d)
  have hh : X * L J = L J * Y := h
  change Y * L (Ring.inverse J) = L (Ring.inverse J) * X
  apply (hj.map L).mul_left_cancel
  rw [← Matrix.mul_assoc,← hh,Matrix.mul_assoc,← map_mul,Ring.mul_inverse_cancel _ hj,
    map_one, Matrix.mul_one,← Matrix.mul_assoc,← map_mul,Ring.mul_inverse_cancel _ hj,
    map_one,Matrix.one_mul]

omit [NeZero d] [Nonempty ι] in
lemma gate_continuous (R : RectangleModule ι d a s) : Continuous (fundamental R) := by
  have he : Continuous (fun z : ℂ =>
      spectralFactor R.centered z 0) := by
    unfold spectralFactor
    fun_prop
  exact Scatter.flatten.toLinearMap.toContinuousLinearMap.continuous.comp he

omit [NeZero d] [Nonempty ι] in
lemma shifted_continuous (R : RectangleModule ι d a s) : Continuous (shifted R) := by
  apply continuous_pi
  intro z
  exact (((gA ι).toLinearMap.toContinuousLinearMap.continuous).comp
    ((gate_continuous R).comp (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)))).mul
    (((gB ι).toLinearMap.toContinuousLinearMap.continuous).comp
    ((gate_continuous R).comp (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal))))

theorem trace (R : RectangleModule ι d a s)
    (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)
    (A : RectangleModule κ d a (s+1)) (B : RectangleModule μ d a (s-1))
    (C : RectangleModule ν d (a+1) s) (D : RectangleModule σ d (a-1) s) :
    TraceSplit (shifted R 1)
      (pencilMatrix (C.tensorPencil D)) (pencilMatrix (A.tensorPencil B))
      (verticalWeight d a s) := by
  have h : TraceSplit (pencilMatrix R.adjacentPencil)
      (pencilMatrix (C.tensorPencil D)) (pencilMatrix (A.tensorPencil B))
      (verticalWeight d a s) :=
    TraceSplit.adjacent R ha₀ ha hs A B C D
      (fun _ e => pencil_wire e) (fun _ e => pencil_wire e)
  intro E _ _ T
  refine TraceSplit.of_limit (l:=𝓝[<] (1:ℝ)) (A:=shifted R 1)
    (A':=pencilMatrix R.adjacentPencil) h (shifted R) (fun t => pencilMatrix (unitaryPencil R t))
    ((shifted_continuous R).continuousWithinAt.tendsto) (approaching R ha₀ ha) ?_ T
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds (show (-1:ℝ) < 1 by norm_num))] with t hu hl
  obtain ⟨U,hU,he⟩ := interior R ha₀ ha (abs_lt.mpr ⟨hl,hu⟩)
  exact ⟨Ring.inverse U,U,Ring.inverse_mul_cancel _ hU,Ring.mul_inverse_cancel _ hU,
    fun z => change_back hU (he z)⟩

end Slots
end Kpz.ThermalDefect
