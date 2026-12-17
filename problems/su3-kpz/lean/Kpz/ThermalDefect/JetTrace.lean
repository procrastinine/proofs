import Kpz.ThermalDefect.PartitionTrace
import Kpz.ThermalDefect.SingleSite
import Kpz.ThermalDefect.LinearResponse

/-!
# From traces of finite derivatives to traces for a whole cell

A finite interaction uses only a finite number of derivatives of the
single-site rate. A test of the resulting cell matrix pulls back to
a continuous test of those derivatives, since the response is linear
and respects register maps.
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


variable {M W T : Beam d} {p : ℝ} {J : Matrix ι κ ℂ}

omit [NeZero d] [NeZero m] [DecidableEq ι] [DecidableEq κ] in
theorem Wire.inputs (hf : Smooth F) (hh : Smooth H)
    (hw : ∀ x, Wire J (F x) (H x)) (i : Fin m) :
    Wire J (inputs m F i) (inputs m H i) :=
  jet_register (J:=J ⊗ₖ (1:One d)) hf hh hw _ _

omit [NeZero d] [NeZero m] [DecidableEq ι] [DecidableEq κ] in
theorem Wire.polynomial {A : Fin m → Term ι d} {B : Fin m → Term κ d}
    (h : ∀ k, Wire J (A k) (B k)) (x : ℝ) :
    Wire J (polynomial A x) (polynomial B x) := by
  simp only [Wire, ThermalDefect.polynomial, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul]
  exact Finset.sum_congr rfl fun k _ => by rw [show _ * _ = _ from h k]

variable (L : Line Q m)

def Line.onInputs (ι : Type) [Fintype ι] [DecidableEq ι] (t : ℝ) :
    (Fin m → Term ι d) →ₗ[ℂ] Term ι (d^m) :=
  registerMap ι Q m L.a + (t:ℂ) • registerMap ι Q m L.b

omit [NeZero d] in
lemma Line.onInputs_apply (hf : Smooth F) (t : ℝ) :
    L.onInputs ι t (inputs m F) = L.transfer F t := by
  simp only [onInputs,LinearMap.add_apply,LinearMap.smul_apply,
    registerMap_inputs Q hf (Nat.le_of_succ_le L.base),
    registerMap_inputs Q hf (Nat.le_of_succ_le L.direction),transfer]

def TraceTest.pull {E : Type} [Fintype E] [DecidableEq E]
    (T : TraceTest Unit (d^m) E) (t : ℝ) : TraceTest (Fin m) d E where
  eval A := T.eval (fun _ => L.onInputs _ t A)
  continuous α := by
    intro _ _
    exact (T.continuous α).comp (continuous_pi fun _ =>
      (L.onInputs α t).toContinuousLinearMap.continuous)
  natural {α β} _ _ _ _ {A B J} h :=
    T.natural fun _ => L.transfer_wire (polynomial_smooth A) (polynomial_smooth B)
      (Wire.polynomial h) t

def Beam.TraceDecomposition (M W T : Beam d) (p : ℝ) : Prop :=
  ∀ m : ℕ, TraceSplit (inputs m M.F) (inputs m W.F) (inputs m T.F) p

omit [NeZero d] in
theorem Beam.Sequence.decomposition (h : Sequence M W T)
    (hp : (Fintype.card W.Aux:ℝ) = p * Fintype.card M.Aux) :
    M.TraceDecomposition W T p :=
  fun _ => TraceSplit.of_exact h.retract h.section_eq h.complete
    (Wire.inputs M.smooth W.smooth h.subspace) (Wire.inputs T.smooth M.smooth h.quotient) hp

theorem Beam.TraceDecomposition.cell (h : M.TraceDecomposition W T p) (t : ℝ) :
    PartitionTrace (L.transfer M.F t) (L.transfer W.F t) (L.transfer T.F t) p := by
  intro E _ _ S
  have he := h m (S.pull L t)
  simpa only [TraceTest.pull,L.onInputs_apply M.smooth,L.onInputs_apply W.smooth,
    L.onInputs_apply T.smooth] using he

end Kpz.ThermalDefect
