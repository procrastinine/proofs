import Kpz.Profile.JetHarmonic
import Kpz.Profile.WaveFused

/-!
# Choosing real rows from the analytic version

Agreement almost everywhere at each real rapidity makes the analytic
paths a permissible choice of real multipliers. This choice gives a
pointwise relation between the measured response and the analytic lift
at the centre of each strip.
-/
noncomputable section
open Real Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped ComplexConjugate Topology
namespace Kpz.Profile.Cut
open Kpz.LaxFamily Scatter.Cell Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum

variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {Ω : Type*} [MeasurableSpace Ω]
  {κ : Kernel ℝ Ω} [IsMarkovKernel κ] {J : JointRows hS q Q κ}

namespace JointRows.Continuation
open Jet
variable (A : J.Continuation)

/-- Change the representatives on the real line without changing the
joint spectrum, the probe vector, or the physical frequency. -/
def realRows : JointRows hS q Q κ where
  normalized := J.normalized
  hermitian := J.hermitian
  traceless := J.traceless
  spectrum := J.spectrum
  ω := J.ω
  frequency := J.frequency
  marginal := J.marginal
  reducing := J.reducing
  F p i u := A.F p i u
  measurable := A.measurable.comp
    (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (Complex.measurable_ofReal.comp (measurable_snd.comp measurable_snd))))
  unit := A.unit
  diagonal i u := (J.diagonal i u).congr ((A.agree i u).mono fun _ h => h.symm)

lemma realRows_test (k : ℝ) (Z : Test Ω) (i : RowIndex d) (u : ℝ) :
    (A.realRows.response k Z).p i u =
      ∫ z, Z.z z * (A.F (k,z) i u).im ∂κ k := rfl

omit [IsMarkovKernel κ] in
lemma realRows_source (k : ℝ) (Z : Test Ω) (j : Fin 2) :
    A.realRows.testedSource j k Z = J.testedSource j k Z := rfl

end JointRows.Continuation
end Kpz.Profile.Cut
