import Kpz.Profile.WaveStripProjection
import Kpz.Profile.WaveStripMeasurable
import Kpz.Profile.ScatterStripKernel

/-!
# Analytic row multipliers in the physical charge law

Every real rectangular row admits a strip multiplier and a normalized
holomorphic phase. The multiplier represents the given spectral row
at each real rapidity. All statements along a path are simultaneous
in its complex argument.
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

namespace JointRows

variable (J : JointRows hS q Q κ)

structure Continuation where
  row : ∀ i : RowIndex d, AnalyticVersion
    (fun u => J.spectrum.coefficient (rectangularRows S hS i u (ev q))) strip
  phase : ∀ i p, PhasePath (fun z => (row i).path (z,p))

def continuation (hh : q.IsHermitian) (ht : trace q = 0) : J.Continuation := by
  classical
  have h (i : RowIndex d) : ∃ V : AnalyticVersion
      (fun u => J.spectrum.coefficient (rectangularRows S hS i u (ev q))) strip,
      ∀ p, PhasePath (fun z => V.path (z,p)) := by
    obtain ⟨V⟩ := (rectangularKernel S hS i hh ht).extend J.spectrum.coefficient
    refine V.phase_version fun r => ?_
    filter_upwards [J.coefficient_row i r] with p hp
    rw [hp,J.unit]
  exact ⟨fun i => (h i).choose,fun i => (h i).choose_spec⟩

variable {J}
namespace Continuation

variable (A : J.Continuation)

def F (p : ℝ × Ω) (i : RowIndex d) (z : ℂ) : ℂ := (A.row i).path (z,p)
def θ (p : ℝ × Ω) (i : RowIndex d) := stripPhase (fun w => (A.row i).path (w,p))

theorem measurable :
    Measurable (fun p : (ℝ × Ω) × (RowIndex d × ℂ) => A.F p.1 p.2.1 p.2.2) := by
  have h : Measurable (fun w : RowIndex d × (ℂ × (ℝ × Ω)) => (A.row w.1).path w.2) :=
    measurable_from_prod_countable_right fun i => (A.row i).measurable
  exact h.comp ((measurable_fst.comp measurable_snd).prodMk
    ((measurable_snd.comp measurable_snd).prodMk measurable_fst))

theorem measurable_θ :
    Measurable (fun p : (ℝ × Ω) × (RowIndex d × ℂ) => A.θ p.1 p.2.1 p.2.2) :=
  measurable_stripPhases (fun i => (A.row i).path) (fun i => (A.row i).measurable)

theorem agree (i : RowIndex d) (u : ℝ) :
    ∀ᵐ p ∂brillouin ⊗ₘ κ, A.F p i u = J.F p i u := by
  filter_upwards [(A.row i).version _ (strip_real u),J.coefficient_row i u] with p hp hq
  rw [(A.row i).real _ (strip_real _)] at hp
  exact hp.symm.trans hq

theorem unit (p : ℝ × Ω) (i : RowIndex d) (u : ℝ) : ‖A.F p i u‖ = 1 := by
  have he := (A.phase i p).exponential _ (strip_real u)
  change Complex.exp (Complex.I * A.θ p i u) = A.F p i u at he
  have hr : (A.θ p i u).im = 0 := (A.phase i p).real u
  rw [← he,Complex.norm_exp,Complex.mul_re,Complex.I_re,Complex.I_im,hr]
  simp

end Continuation

theorem analytic_phases (J : JointRows hS q Q κ) (hh : q.IsHermitian) (ht : trace q = 0) :
    let A := J.continuation hh ht
    Measurable (fun p : (ℝ × Ω) × (RowIndex d × ℂ) => A.F p.1 p.2.1 p.2.2) ∧
    Measurable (fun p : (ℝ × Ω) × (RowIndex d × ℂ) => A.θ p.1 p.2.1 p.2.2) ∧
    (∀ i (u : ℝ), ∀ᵐ p ∂brillouin ⊗ₘ κ, A.F p i u = J.F p i u) ∧
    ∀ p i, AnalyticOnNhd ℂ (A.F p i) strip ∧ AnalyticOnNhd ℂ (A.θ p i) strip ∧
      (∀ z ∈ strip, A.F p i z * conj (A.F p i (conj z)) = 1 ∧
        Complex.exp (Complex.I * A.θ p i z) = A.F p i z) ∧
      (∀ u : ℝ, (A.θ p i u).im = 0) ∧ ‖A.θ p i 0‖ ≤ Real.pi := by
  let A := J.continuation hh ht
  refine ⟨A.measurable,A.measurable_θ,A.agree,fun p i => ?_⟩
  have h := A.phase i p
  exact ⟨h.analytic,h.lift,fun z hz => ⟨h.reflection _ hz,h.exponential _ hz⟩,
    h.real,h.normalized⟩

end JointRows
end Kpz.Profile.Cut
