import Kpz.ThermalDefect.SlotStack
import Kpz.ThermalDefect.WeightedPair
import Kpz.ThermalState.FusionSlotLog

/-!
# A common physical subspace for single auxiliary rows

A physical spin sits inside a finite product of fundamental sites.
To compare products of auxiliary rows it is enough to know the
restriction identity separately for each row, away from the axis.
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

variable {k c r : ℕ} [NeZero k]
  {R : RectangleModule ι k a s} {A : RectangleModule κ k c r}
  {U : ℂ → Term ι d} {V : ℂ → Term κ d}


structure Placement (k d b m : ℕ) where
  j : Matrix (Cfg k (b*m)) (Fin d) ℂ
  p : Matrix (Fin d) (Cfg k (b*m)) ℂ
  left : p*j = 1

variable {P : Placement k d b m}

def Placement.realizes (P : Placement k d b m)
    (R : RectangleModule ι k a s) (U : ℂ → Term ι d) : Prop :=
  ∀ z : ℂ, z.re ≠ 0 →
    Restricts P.j (orderedSlots (slotGate (b:=b) (m:=m) R z))
      (topPolynomial a s b m z • U z)

def double (R : RectangleModule ι k a s) (A : RectangleModule κ k c r)
    (x y z : ℂ) : Term (ι × κ) k :=
  gA κ (fundamental R (z+x)) * gB ι (fundamental A (z+y))

def Placement.read (P : Placement k d b m) (U : ℂ → Term ι k) (z : ℂ) : Term ι d :=
  product (b:=b) (m:=m) P.p P.j U z

omit [NeZero k] [NeZero d] in
lemma shifted_slot (R : RectangleModule ι k a s) (z x : ℂ) (p : Fin (b*m)) :
    fundamental R (z+Complex.I*slotShift p+x) = slotGate R (z+x) p := by
  simp only [fundamental,slotGate,spectralFactor,zero_add]
  rw [add_comm (Complex.I * _),add_assoc,add_comm (Complex.I * _) x,← add_assoc]

omit [NeZero k] [NeZero d] in
lemma Placement.realizes.stack (h : P.realizes R U) (g : P.realizes A V) {z x y : ℂ}
    (hx : (z+x).re ≠ 0) (hy : (z+y).re ≠ 0) :
    P.read (double R A x y) z =
      (topPolynomial a s b m (z+x) * topPolynomial c r b m (z+y)) •
      ordered U V (z+x) (z+y) := by
  have he := ((h _ hx).pair (g _ hy)).physical P.left
  simp only [Placement.read,product,substitute,double,shifted_slot]
  rw [two_rows,he,map_smul,map_smul,smul_mul_smul_comm,ordered]

omit [NeZero k] [NeZero d] in
lemma Placement.realizes.centre (h : P.realizes R U) (g : P.realizes A V)
    {z : ℂ} (hz : z.re ≠ 0) :
    P.read (pencilMatrix (R.tensorPencil A)) z =
      (topPolynomial a s b m z * topPolynomial c r b m z) • ordered U V z z := by
  have he : pencilMatrix (R.tensorPencil A) = double R A 0 0 := by
    ext1 t
    rw [double,add_zero,tensor]
  rw [he,h.stack g (by simpa) (by simpa),add_zero]

omit [NeZero k] [NeZero d] in
lemma Placement.realizes.edge (h : P.realizes R U) {z : ℂ} (hz : z.re ≠ 0) :
    P.read (shifted R 1) z =
      (topPolynomial a s b m (z+tip) * topPolynomial a s b m (z-tip)) •
      ordered U U (z+tip) (z-tip) := by
  have he : shifted R 1 = double R R tip (-tip) := by
    ext1 t
    simp [shifted,double,sub_eq_add_neg]
  rw [he,h.stack h (by simpa [tip] using hz) (by simpa [tip] using hz),← sub_eq_add_neg]

end Slots
end Kpz.ThermalDefect
