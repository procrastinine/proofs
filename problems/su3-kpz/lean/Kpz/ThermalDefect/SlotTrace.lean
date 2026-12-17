import Kpz.ThermalDefect.FusionTrace
import Kpz.ThermalDefect.TestAlgebra

/-!
# Substituting a physical site in the trace identity

The input and output maps on the physical sites are arbitrary.
They need not be isometric. The relative weights are determined
before these maps are chosen.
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

variable {E : Type} [Fintype E] [DecidableEq E]

def physicalBlock (L : Matrix (Fin m) E ℂ) (J : Matrix E (Fin m) ℂ)
    (X : PairM ι E) : Term ι m :=
  ((1:Mat ι) ⊗ₖ L) * X * ((1:Mat ι) ⊗ₖ J)

theorem Wire.physical {i : Matrix ι κ ℂ} {X : PairM ι E} {Y : PairM κ E}
    (h : Wire i X Y) (L : Matrix (Fin m) E ℂ) (J : Matrix E (Fin m) ℂ) :
    Wire i (physicalBlock L J X) (physicalBlock L J Y) := by
  have he : ((1:Mat ι) ⊗ₖ J) * (i ⊗ₖ (1:One m)) =
      (i ⊗ₖ (1:Mat E)) * ((1:Mat κ) ⊗ₖ J) := by
    rw [← mul_kronecker_mul,← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_one]
  have hf : ((1:Mat ι) ⊗ₖ L) * (i ⊗ₖ (1:Mat E)) =
      (i ⊗ₖ (1:One m)) * ((1:Mat κ) ⊗ₖ L) := by
    rw [← mul_kronecker_mul,← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_one]
  unfold Wire at h ⊢
  rw [physicalBlock,physicalBlock, Matrix.mul_assoc,he,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ X,h,← Matrix.mul_assoc,hf]
  simp only [Matrix.mul_assoc]

omit [NeZero d] in
lemma Wire.orderedSlots {i : Matrix ι κ ℂ} {L : Fin n → Term ι d} {M : Fin n → Term κ d}
    (h : ∀ p, Wire i (L p) (M p)) :
    Wire i (Fusion.orderedSlots L) (Fusion.orderedSlots M) := by
  unfold Fusion.orderedSlots
  induction List.finRange n with
  | nil => simp [Wire]
  | cons p l ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons]
    exact Wire.mul (intertwine_site (h p) p) ih

namespace Slots

def substitute (L : Matrix (Fin m) (Cfg d n) ℂ) (J : Matrix (Cfg d n) (Fin m) ℂ)
    (v : Fin n → ℂ) : TraceTest ℂ d (Fin m) where
  eval U := physicalBlock L J (orderedSlots (fun p => U (v p)))
  continuous α := by
    intro _ _
    unfold physicalBlock
    refine (continuous_const.matrix_mul ?_).matrix_mul continuous_const
    unfold orderedSlots
    induction List.finRange n with
    | nil => simp; exact continuous_const
    | cons p l ih =>
      simp only [List.map_cons,List.prod_cons]
      exact (((thA (α:=α) (d:=d) p).toLinearMap.toContinuousLinearMap.continuous).comp
        (continuous_apply (v p))).mul ih
  natural h := (Wire.orderedSlots fun p => h (v p)).physical L J

def product (L : Matrix (Fin n) (Cfg d (b*m)) ℂ) (J : Matrix (Cfg d (b*m)) (Fin n) ℂ)
    (U : ℂ → Term ι d) (z : ℂ) : Term ι n :=
  (substitute L J (fun p => z+Complex.I*slotShift p)).eval U

variable [Nonempty ι] [Nonempty κ] [Nonempty μ] [Nonempty ν] [Nonempty σ]

/-- The same decomposition holds on an arbitrary physical block at
all centres, and the same register test can examine several centres. -/
theorem physical_trace (R : RectangleModule ι d a s)
    (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)
    (A : RectangleModule κ d a (s+1)) (B : RectangleModule μ d a (s-1))
    (C : RectangleModule ν d (a+1) s) (D : RectangleModule σ d (a-1) s)
    (L : Matrix (Fin n) (Cfg d (b*m)) ℂ) (J : Matrix (Cfg d (b*m)) (Fin n) ℂ) :
    TraceSplit (product (b:=b) (m:=m) L J (shifted R 1))
      (product (b:=b) (m:=m) L J (pencilMatrix (C.tensorPencil D)))
      (product (b:=b) (m:=m) L J (pencilMatrix (A.tensorPencil B)))
      (verticalWeight d a s) :=
  TraceSplit.substitute (trace R ha₀ ha hs A B C D)
    (fun z => substitute L J (fun p => z+Complex.I*slotShift (b:=b) (m:=m) p))

end Slots
end Kpz.ThermalDefect
