import Kpz.ThermalDefect.ScalarInput
import Kpz.ThermalDefect.Rectangle

/-!
# Single-site data for a family of thermal rows

The interaction follows a line in a finite space of flows. A register
contributes one smooth matrix on the register and one physical site.
All cells, infinitesimal perturbations and open-chain limits are then
determined by these data.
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

open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy
variable {N m : ℕ} [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
    {Q : RationalSquare V} {c : Flows}

variable {F : ℝ → Term ι d} {H : ℝ → Term κ d}

open Kpz.Profile.Cut.Jet


structure Line (Q : RationalSquare V) (m : ℕ) where
  a : Flows
  b : Flows
  base : width a + 1 ≤ m
  direction : width b + 1 ≤ m

structure Beam (d : ℕ) where
  Aux : Type
  [finite : Fintype Aux]
  [equal : DecidableEq Aux]
  [nonempty : Nonempty Aux]
  F : ℝ → Term Aux d
  smooth : Smooth F

attribute [instance] Beam.finite Beam.equal Beam.nonempty

structure SpectralRow (Q : RationalSquare V) where
  Aux : Type
  [finite : Fintype Aux]
  [equal : DecidableEq Aux]
  [nonempty : Nonempty Aux]
  U : ℂ → Term Aux d
  gate : ProbeGate Q U

attribute [instance] SpectralRow.finite SpectralRow.equal SpectralRow.nonempty

variable (L : Line Q m)

def Line.bond (t : ℝ) :=
  affineBond (Q.cellEnergy L.base) (Q.cellEnergy L.direction) t

def Line.interaction (t : ℝ) := L.a + t • L.b

def Line.transfer (F : ℝ → Term ι d) (t : ℝ) :=
  response Q m F L.a + (t:ℂ) • response Q m F L.b

def Beam.row (X : Beam d) (t : ℝ) : Row (d^m) where
  Aux := X.Aux
  input := L.transfer X.F t

def SpectralRow.curve (R : SpectralRow Q) : Curve (d^m) where
  Aux := R.Aux
  A := entrance Q m R.U L.a
  B := entrance Q m R.U L.b

omit [NeZero d] in
def SpectralRow.atPoint (R : SpectralRow Q) (w : ℂ) (hw : Strip.inside w) : Beam d where
  Aux := R.Aux
  F := field R.U w
  smooth := R.gate.toHolomorphic.jet.smooth _ hw

def Beam.follow (X : Beam d) (R : SpectralRow Q) (w : ℂ) (hw : Strip.inside w) :
    Beam d where
  Aux := X.Aux × R.Aux
  F := fun t => incoming (X.F t) (displaced R.U w t) (field R.U w t)
  smooth := (perturbed_jet R.gate.toHolomorphic X.smooth).smooth w hw

def Beam.offset (X : Beam d) (a : ℝ → ℂ) (ha : ContDiff ℝ ∞ a) : Beam d where
  Aux := X.Aux
  F := fun t => X.F t + scalarInput X.Aux d a t
  smooth := X.smooth.add (scalar_smooth _ _ ha)

lemma Line.transfer_skew (hs : Smooth F) (h : Skew F) (t : ℝ) :
    (L.transfer F t)ᴴ = L.transfer F t := by
  rw [transfer,conjTranspose_add,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    h.response Q hs (Nat.le_of_succ_le L.base),
    h.response Q hs (Nat.le_of_succ_le L.direction)]

lemma SpectralRow.herm (R : SpectralRow Q) (t u : ℝ) :
    ((R.curve L).row t u).inputᴴ = ((R.curve L).row t u).input :=
  L.transfer_skew (R.gate.toHolomorphic.jet.smooth _ (real_inside u))
    (R.gate.real_skew u) t

lemma SpectralRow.passage (R : SpectralRow Q) (t : ℝ) {w : ℂ} (hw : Strip.inside w) :
    Through (L.bond t) (blockGate m (R.U w)) (L.transfer (field R.U w) t) :=
  (R.gate.through L.base hw).affine (R.gate.through L.direction hw) t

lemma Line.transfer_wire {J : Matrix ι κ ℂ} (hf : Smooth F) (hh : Smooth H)
    (h : ∀ u, Wire J (F u) (H u)) (t : ℝ) :
    Wire J (L.transfer F t) (L.transfer H t) :=
  (Wire.response_map h Q hf hh (Nat.le_of_succ_le L.base)).add
    ((Wire.response_map h Q hf hh (Nat.le_of_succ_le L.direction)).smul (t:ℂ))

lemma Line.transfer_offset {a : ℝ → ℂ} (hf : Smooth F) (ha : ContDiff ℝ ∞ a)
    (t : ℝ) :
    L.transfer (fun u => F u + scalarInput ι d a u) t =
    L.transfer F t + (shiftMean L.a a + (t:ℂ) * shiftMean L.b a) • 1 := by
  rw [transfer,transfer, shifted_response Q hf ha (Nat.le_of_succ_le L.base),
    shifted_response Q hf ha (Nat.le_of_succ_le L.direction),smul_add,add_smul,mul_smul]
  abel

lemma Beam.follow_cell (X : Beam d) (R : SpectralRow Q) (w : ℂ) (hw : Strip.inside w)
    (t : ℝ) :
    L.transfer (X.follow R w hw).F t =
    incoming (L.transfer X.F t) (blockGate m (R.U w)) (L.transfer (field R.U w) t) := by
  change L.transfer (fun u => incoming (X.F u) (displaced R.U w u) (field R.U w u)) t = _
  unfold Line.transfer
  rw [R.gate.complex_product X.smooth (Nat.le_of_succ_le L.base) hw,
    R.gate.complex_product X.smooth (Nat.le_of_succ_le L.direction) hw]
  simp only [incoming,entrance,map_add,map_smul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_add]
  abel

end Kpz.ThermalDefect
