import Kpz.ThermalDefect.Continuation

/-!
# The effect of a spectral derivative at the entrance of a cell

A displacement of the auxiliary parameter produces a matrix on one
site. The physical probe transports this matrix through the cell before
the coefficients of the interaction are extracted. The transport is
independent of the representation on the external register.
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


def coefficient (Q : RationalSquare V) (m : ℕ) [NeZero m] (F : ℝ → Term ι d) (n : ℕ) :=
  iteratedDeriv n (Probe.endpoint Q m F) 0

def response (Q : RationalSquare V) (m : ℕ) [NeZero m] (F : ℝ → Term ι d) (c : Flows) :=
  encodeRegister ι d m (∑ n ∈ c.support, c n • (Complex.I • coefficient Q m F n))

theorem response_real {R : Gate ι d} {K : ℝ → Term ι d}
    (h : Intertwines Q R K) (hc : width c + 1 ≤ m) :
    Through (Q.cellEnergy hc) (cellGate R m).R (response Q m (source K) c) :=
  of_interchange h hc

lemma moved_eq (Q : RationalSquare V) (hf : Smooth F) (hn : n < m) :
    iteratedDeriv n (Probe.moved Q (0 : Fin m) m F) 0 =
      eA2 (Fin d) (coefficient Q m F n) := by
  rw [Probe.same_endpoint (m:=m) Q hf n (by omega)]
  exact iterated_linear ((eA2 (Fin d)).toLinearMap.restrictScalars ℝ)
    (Probe.smooth_endpoint Q hf) n 0

lemma moved_trace [Nonempty ι] (Q : RationalSquare V) (m : ℕ) [NeZero m]
    (F : ℝ → Term ι d) (z : ℝ) :
    ntr (Probe.moved Q (0 : Fin m) m F z) = ntr (F z) := by
  rw [Probe.moved, Ad, ntr_mul_comm, ← Matrix.mul_assoc, ← eB2_conjTranspose,
    ← map_mul, mul_eq_one_comm.mp (walk_unit Q _ _ _), map_one, Matrix.one_mul, ntr_hom]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
omit [Fintype ι] [DecidableEq ι] in
lemma jet_map {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f : A →L[ℝ] E) {g : ℝ → A} (hg : ContDiff ℝ ∞ g)
    (n : ℕ) (z : ℝ) :
    iteratedDeriv n (fun u => f (g u)) z = f (iteratedDeriv n g z) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih, iteratedDeriv_succ]
    have he := (hg.differentiable_iteratedDeriv n (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)) z).hasDerivAt
    exact (f.hasFDerivAt.comp_hasDerivAt z he).deriv

end

def meanMap (ι : Type) [Fintype ι] [DecidableEq ι] : Mat ι →L[ℝ] ℂ :=
  ((Fintype.card ι : ℂ)⁻¹ • (Matrix.traceLinearMap ι ℂ ℂ)).restrictScalars ℝ |>.toContinuousLinearMap

lemma coefficient_trace [Nonempty ι] (Q : RationalSquare V) (hf : Smooth F) (hn : n < m) :
    ntr (coefficient Q m F n) = iteratedDeriv n (fun z => ntr (F z)) 0 := by
  rw [← ntr_hom (eA2 (Fin d)), ← moved_eq Q hf hn, ← funext (moved_trace Q m F)]
  exact (jet_map (meanMap ((ι × Fin d) × Cfg d m)) (Probe.smooth_moved Q hf (0 : Fin m) m) n 0).symm

theorem response_trace [Nonempty ι] (Q : RationalSquare V) (hf : Smooth F)
    (hc : width c ≤ m) :
    ntr (response Q m F c) =
    ∑ n ∈ c.support, c n • (Complex.I * iteratedDeriv n (fun z => ntr (F z)) 0) := by
  rw [response, ntr_hom, ntr, trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  rw [← coefficient_trace Q hf (show n < m from by have := width_le.mp hc n hn; omega),
    ntr, trace_smul, trace_smul, Complex.real_smul]
  simp only [Complex.real_smul, smul_eq_mul]
  ring

end Kpz.ThermalDefect
