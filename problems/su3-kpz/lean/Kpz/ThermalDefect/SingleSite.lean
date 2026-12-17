import Kpz.ThermalDefect.Beam

/-!
# From a diagram on one site to the corresponding diagram on a cell

The four maps are kept fixed as the physical probe is displaced.
Neither orthogonality of the two sectors nor irreducibility is used.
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

variable {J : Type} {L : Line Q m} {P : J → SpectralRow Q}
    {M W T : Beam d} {s r : Finset J} {u : ℝ}


namespace Beam

structure Change (X Y : Beam d) where
  i : Matrix X.Aux Y.Aux ℂ
  j : Matrix Y.Aux X.Aux ℂ
  left : i * j = 1
  right : j * i = 1
  action : ∀ v, Wire i (X.F v) (Y.F v)

structure Sequence (X Y Z : Beam d) where
  i : Matrix X.Aux Y.Aux ℂ
  r : Matrix Y.Aux X.Aux ℂ
  p : Matrix Z.Aux X.Aux ℂ
  j : Matrix X.Aux Z.Aux ℂ
  retract : r * i = 1
  section_eq : p * j = 1
  complete : i*r+j*p = 1
  subspace : ∀ v, Wire i (X.F v) (Y.F v)
  quotient : ∀ v, Wire p (Z.F v) (X.F v)

def Change.refl (X : Beam d) : Change X X where
  i := 1
  j := 1
  left := Matrix.one_mul _
  right := Matrix.one_mul _
  action := by intro v; rw [Wire,one_kronecker_one,Matrix.one_mul,Matrix.mul_one]

def Sequence.cell (h : Sequence M W T) (L : Line Q m) (t : ℝ) :
    Exact (L.transfer M.F t) (L.transfer W.F t) (L.transfer T.F t) where
  i := h.i
  r := h.r
  p := h.p
  j := h.j
  retract := h.retract
  section_eq := h.section_eq
  complete := h.complete
  subspace := L.transfer_wire M.smooth W.smooth h.subspace t
  quotient := L.transfer_wire T.smooth M.smooth h.quotient t

def Change.cell (h : Change M W) (L : Line Q m) (t : ℝ) :
    BasisChange (L.transfer M.F t) (L.transfer W.F t) where
  i := h.i
  j := h.j
  left := h.left
  right := h.right
  action := L.transfer_wire M.smooth W.smooth h.action t

def combine (X : Beam d) (R : SpectralRow Q) (w : ℂ) (hw : Strip.inside w)
    (h : Change M (X.follow R w hw)) (L : Line Q m) (t : ℝ) :
    Joins (L.bond t) (X.row L t) ((R.curve L).row t w) (M.row L t) where
  R := blockGate m (R.U w)
  W := exitTerm (blockGate m (R.U w)) (L.transfer (field R.U w) t)
  passage := (R.passage L t hw).passage
  change := {
    i := h.i
    j := h.j
    left := h.left
    right := h.right
    action := by
      have he := L.transfer_wire M.smooth (X.follow R w hw).smooth h.action t
      unfold Wire at he
      rw [X.follow_cell L R w hw t] at he
      exact he }

def empty (a : ℝ → ℂ) (ha : ContDiff ℝ ∞ a) : Beam d where
  Aux := Unit
  F := scalarInput Unit d a
  smooth := scalar_smooth Unit d ha

lemma scalar_centred (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (L : Line Q m) (t : ℝ) (a : ℝ → ℂ) (ha : ContDiff ℝ ∞ a) :
    centred (L.transfer (scalarInput ι d a) t) = 0 := by
  rw [Line.transfer,scalar_response _ Q ha (Nat.le_of_succ_le L.base),
    scalar_response _ Q ha (Nat.le_of_succ_le L.direction),smul_smul,← add_smul,
    centred,ntr_smul,ntr_one,mul_one,sub_self]

lemma empty_centred (L : Line Q m) (t : ℝ) (a : ℝ → ℂ) (ha : ContDiff ℝ ∞ a) :
    centred (L.transfer (scalarInput Unit d a) t) = 0 :=
  scalar_centred Unit L t a ha

def offset_change (X : Beam d) (a : ℝ → ℂ) (ha : ContDiff ℝ ∞ a) (L : Line Q m) (t : ℝ) :
    BasisChange (centred (L.transfer (fun v => X.F v + scalarInput X.Aux d a v) t))
      (centred (L.transfer X.F t)) where
  i := 1
  j := 1
  left := Matrix.one_mul _
  right := Matrix.one_mul _
  action := by
    change Wire (1 : Mat X.Aux)
      (centred (L.transfer (fun v => X.F v + scalarInput X.Aux d a v) t))
      (centred (L.transfer X.F t))
    rw [Line.transfer_offset L X.smooth ha t, centre_plus, Wire,
      one_kronecker_one, Matrix.one_mul, Matrix.mul_one]

end Beam

def SpectralRow.realBeam (R : SpectralRow Q) (u : ℝ) := R.atPoint u (real_inside u)

/-- The two directions of the rectangle recurrence allow missing
neighbours at the boundary and an overall change of phase. -/
inductive Factors (P : J → SpectralRow Q) (u : ℝ) : Finset J → Beam d → Prop
  | empty (a : ℝ → ℂ) (ha : ContDiff ℝ ∞ a) : Factors P u ∅ (.empty a ha)
  | idle (R : SpectralRow Q) (h : R.U = fun _ => 1) : Factors P u ∅ (R.realBeam u)
  | leaf (j : J) : Factors P u {j} ((P j).realBeam u)
  | append {s r : Finset J} {X : Beam d} (h : Factors P u s X)
      (R : SpectralRow Q) (g : Factors P u r (R.realBeam u)) (hd : Disjoint s r) :
      Factors P u (s.disjUnion r hd) (X.follow R u (real_inside u))
  | phase {s : Finset J} {X : Beam d} (h : Factors P u s X)
      (a : ℝ → ℂ) (ha : ContDiff ℝ ∞ a) : Factors P u s (X.offset a ha)

theorem Factors.cell (h : Factors P u s M) (L : Line Q m) (t : ℝ) :
    Stack (L.bond t) (fun j => ((P j).curve L).row t u) s (M.row L t) := by
  induction h with
  | empty a ha => exact .boundary _ (Beam.empty_centred L t a ha)
  | idle R h =>
    apply Stack.boundary
    change centred (L.transfer (field R.U u) t) = 0
    have he : field R.U u = scalarInput R.Aux d (fun _ => 0) := by
      funext x
      simp [h,field,displaced,tangent,scalarInput]
      exact deriv_const _ _
    rw [he]
    exact Beam.scalar_centred R.Aux L t _ contDiff_const
  | leaf j => exact .leaf j
  | @append s r X h R g hd ih ig =>
    exact .mul (Beam.combine X R u (real_inside u) (Beam.Change.refl _) L t) ih ig hd
  | @phase s X h a ha ih => exact Stack.phase (Y:=X.row L t) (X.offset_change a ha L t) ih

end Kpz.ThermalDefect
