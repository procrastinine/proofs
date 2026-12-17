import Kpz.ThermalDefect.BlockTrace
import Kpz.Profile.ScatterAdjacentWeightsExact
import Kpz.Profile.ScatterUniversal

/-!
# Rectangular traces for arbitrary physical spectators

The classification of pairs of spins gives an identity for traces
of matrices on the registers. Here it is applied to any finite
system constructed functorially from the same quadratic pencil.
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

variable {Q : Pencil (Fin d) (Mat ι)} {P : Pencil (Fin d) (Mat κ)}

def pencilMatrix (P : Pencil (Fin d) (Mat ι)) (z : ℂ) : Term ι d :=
  Scatter.flatten (z^2 • (1 : Matrix (Fin d) (Fin d) (Mat ι)) +
    (z*Complex.I) • P.S - P.C)

omit [NeZero d] in
lemma pencil_product (A B : Matrix (Fin d) (Fin d) (Mat ι)) (z : ℂ) :
    pencilMatrix (pencil A B) z =
      Scatter.flatten (spectralFactor A z 0 * spectralFactor B z 0) := by
  rw [spectral_product,zero_add]
  rfl

omit [NeZero d] in
lemma pencil_wire {U : Matrix ι κ ℂ} (h : P.Embeds Q U) (z : ℂ) :
    Wire U (pencilMatrix Q z) (pencilMatrix P z) := by
  apply Wire.entry_iff.mpr
  intro a b i j
  have he : (z^2 • (if i = j then 1 else 0) +
        (z*Complex.I) • Q.S i j - Q.C i j) * U =
      U * (z^2 • (if i = j then 1 else 0) +
        (z*Complex.I) • P.S i j - P.C i j) := by
    rw [Matrix.sub_mul,Matrix.add_mul,Matrix.mul_sub,Matrix.mul_add,Matrix.smul_mul,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,h.linear,h.constant]
    by_cases eq : i = j <;> simp [eq]
  simpa only [pencilMatrix,Scatter.flatten_apply,Matrix.mul_apply,Matrix.sub_apply,
      Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply] using congrFun (congrFun he a) b

variable [Nonempty ι] [Nonempty κ] [Nonempty μ] [Nonempty ν] [Nonempty σ]

theorem TraceSplit.adjacent {J : Type}
    (R : RectangleModule ι d a s) (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)
    (A : RectangleModule κ d a (s+1)) (B : RectangleModule μ d a (s-1))
    (C : RectangleModule ν d (a+1) s) (D : RectangleModule σ d (a-1) s)
    {F : J → Term (ι × ι) n} {G : J → Term (ν × σ) n} {H : J → Term (κ × μ) n}
    (hv : ∀ i, (C.tensorPencil D).Embeds R.adjacentPencil i → ∀ t, Wire i (F t) (G t))
    (hh : ∀ i, (A.tensorPencil B).Embeds R.adjacentPencil i → ∀ t, Wire i (F t) (H t)) :
    TraceSplit F G H (verticalWeight d a s) := by
  refine TraceSplit.of_blocks hv hh ?_
  intro X Y Z hv' hh'
  rw [add_comm]
  exact R.adjacent_trace ha₀ ha hs A B C D (fun i hi => (hh' i hi).symm)
    (fun i hi => (hv' i hi).symm)

end Kpz.ThermalDefect
