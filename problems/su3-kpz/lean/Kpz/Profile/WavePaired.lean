import Kpz.Profile.WaveStripAction
import Kpz.Profile.ScatterProductKernel

/-!
# Action of the paired rectangular gate on the physical charge

The local trace formula at opposite imaginary rapidities identifies
the full tracial vector on the charge spectrum. The shift variable
t in the gate equals twice the imaginary part of its upper argument.
-/
noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}

namespace JointRows.Continuation

variable {J : JointRows hS q Q κ} (A : J.Continuation)

theorem paired_charge [IsMarkovKernel κ] (hJ : J.Physical) (hq : trace q = 0)
    (i : RowIndex d) (u t : ℝ) (ht : |t| < 1) :
    pairedRows i u t ht.le (ev q) ∈ J.spectrum.space ∧
      ∀ᵐ p ∂brillouin ⊗ₘ κ, J.spectrum.coefficient (pairedRows i u t ht.le (ev q)) p =
        A.F p i (upperPoint u t) * A.F p i (conj (upperPoint u t)) := by
  refine A.pair_value hJ i (upper_mem_strip ht u) _ (fun x hx => ?_)
  exact ⟨pairedRectangularKernel S hS i x (ev q) hx (ev_mem_L0 hq).1,
    pairedRectangularKernel_pair S hS i x (ev q) hx (ev_mem_L0 hq).1 u t ht⟩

end JointRows.Continuation
end Kpz.Profile.Cut
