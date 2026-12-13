import Kpz.Profile.WaveInnovationKernel
import Kpz.Profile.WaveInnovationComplex
import Kpz.Profile.WaveAngleHarmonic

/-!
# The physical row estimate at complex rapidity

The one-site charge identity relates the physical phase to the
transported auxiliary charge. Continuing its innovation gives a
uniform estimate for each complex argument in the physical strip.
All constants here use the normalized local charge.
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


namespace Innovation

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {a s : ℕ} (R : RectangleModule ι d a s) (S : Kpz.LaxFamily.Setting n d)
  (hS : IsDefiningSU S) (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)


def complexBound (q : Matrix (Fin d) (Fin d) ℂ) := 49 * (4 * π) * gramBound q

omit [NeZero d] in
lemma complexBound_nonneg (q : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ complexBound q := by
  have hp := gramBound_nonneg q
  unfold complexBound
  positivity

variable [IsMarkovKernel κ]

theorem row_bound (hs : 1 ≤ s) (hh : q.IsHermitian) (ht : trace q = 0)
    {D : ChargeSpectrum q κ} (hD : Function.Surjective D.transform)
    {F : ℝ × Ω → ℂ → ℂ} (hf : ∀ p, AnalyticOnNhd ℂ (F p) strip)
    (hm : ∀ k z, Measurable (fun w => F (k,w) z))
    (hd : ∀ u : ℝ, (R.realGate S hS ha.le ha₀ u).Trow (qv q 0) ∈ D.space)
    (hv : ∀ u : ℝ, ∀ᵐ p ∂brillouin ⊗ₘ κ,
      D.coefficient ((R.realGate S hS ha.le ha₀ u).Trow (qv q 0)) p = F p u)
    {z : ℂ} (hz : z ∈ strip) :
    ∀ᵐ k ∂brillouin, Integrable (fun w => ‖F (k,w) z - 1‖^2) (κ k) ∧
      ∫ w, ‖F (k,w) z - 1‖^2 ∂κ k ≤
        complexBound q * Dk k ^ 2 * s ^ 2 * (s + |z.re|)^2 / (1-2*|z.im|) := by
  let x := vector R S hS ha₀ ha q
  let K := kernel R S hS ha₀ ha hs hh ht
  have hc (u : ℝ) : cut R S hS ha₀ ha q u ∈ H0 :=
    bn_centered _ (R.trace_action_zero ha.le ht) _
  have he (u : ℝ) :
      qv q 0 - (R.realGate S hS ha.le ha₀ u).Trow (qv q 0) =
        cut R S hS ha₀ ha q u - Sh (-1) (cut R S hS ha₀ ha q u) :=
    gate_gradient _ (charge R S hS ha₀ ha hh ht u).comm
  have hx (u) : x u ∈ D.space :=
    ChargeSpectrum.innovation_mem _ (ChargeSpectrum.gradient_mem (hd u) D.charge (hc u) (he u))
  have hv' (u : ℝ) : ∀ᵐ p ∂brillouin ⊗ₘ κ,
      momentumFactor (spectralW (halfWidth a s) u) (Abel.phase p.1) * (1-F p u) =
        (1-Abel.phase p.1) * D.coefficient (x u) p :=
    ChargeSpectrum.innovation_balance (F := fun p => F p u) _ (hd u) (hc u) (he u) (hv u)
  have h := square_error (x := x) hD hx K (orthogonal R S hS ha₀ ha hs hh ht)
    hf hm (width_ge_one ha₀ hs) hv' hz
  have hK : ‖K.K (conj z) z‖ ≤ gramBound q * s^2 * (s + |z.re|)^2 / (1-2*|z.im|) :=
    gram_norm R ha₀ ha hs ht hz
  filter_upwards [h] with k hk
  refine ⟨hk.1,hk.2.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ 4 * π))
    (by positivity : 0 ≤ 49 * Dk k^2)).trans_eq ?_
  unfold complexBound
  ring

end Innovation

namespace JointRows
namespace Continuation

variable {J : JointRows hS q Q κ} (A : J.Continuation) [IsMarkovKernel κ]

theorem complex_error (hJ : J.Physical) (i : RowIndex d) {z : ℂ} (hz : z ∈ strip) :
    ∀ᵐ k ∂brillouin, Integrable (fun w => ‖A.F (k,w) i z - 1‖^2) (κ k) ∧
      ∫ w, ‖A.F (k,w) i z - 1‖^2 ∂κ k ≤
        Innovation.complexBound Q * Dk k ^ 2 * ((i.2:ℝ)+1)^2 *
          ((i.2:ℝ)+1 + |z.re|)^2 / (1-2*|z.im|) := by
  let R := exteriorRectangle (row_height i) (i.2+1)
  have hv (u : ℝ) : ∀ᵐ p ∂brillouin ⊗ₘ κ,
      J.spectrum.coefficient (rectangularRows S hS i u (qv Q 0)) p = A.F p i u := by
    rw [← J.normalized]
    filter_upwards [J.coefficient_row i u,A.agree i u] with p hp ha
    exact hp.trans ha.symm
  have hm (k : ℝ) (w : ℂ) : Measurable (fun t => A.F (k,t) i w) :=
    (A.measurable_fibre k i).comp measurable_prodMk_right
  have h := Innovation.row_bound R S hS (Nat.succ_pos _) (row_height_lt i) (Nat.succ_pos _)
    J.hermitian J.traceless hJ.surjective (F := fun p => A.F p i)
    (fun p => (A.phase i p).analytic) hm (fun u => (J.diagonal i u).stable _ J.spectrum.charge)
    hv hz
  simpa only [Nat.cast_succ] using h

end Continuation
end JointRows
end Kpz.Profile.Cut
