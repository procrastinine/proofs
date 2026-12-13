import Kpz.Profile.JetSide

/-!
# Estimating the Green flux from the two boundary errors

To approximate the momentum and frequency it suffices to test a single
strip at a time. The two errors are measured on the physical law. The
source is located at height and width one, whereas the harmonic error
is summed with the incoming Green weight.
-/

noncomputable section

open Real Filter Set MeasureTheory ProbabilityTheory Matrix
namespace Kpz.Profile.Cut

open Kpz.LaxFamily Scatter.Cell

variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {Ω : Type*} [MeasurableSpace Ω]
  {κ : Kernel ℝ Ω} [IsMarkovKernel κ] {C : Cutoff} {B M N k : ℝ}
open Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum

namespace JointRows

open Jet
variable (J : JointRows hS q Q κ) [NeZero (d-1)]

/-- The same error parameter works for both derivatives. -/
structure Harmonic (k E : ℝ) (N : ℝ) : Prop where
  origin : ∀ (j : Fin 2) (Z : Test Ω),
    |J.testedSource j k Z - (J.response k Z).start 0 0 j| ≤ E
  local_defect : ∀ (Z : Test Ω) (m : ℕ), (m:ℝ)+1 ≤ 3*N →
    ∀ (a : Plane d) (u : ℝ), |(J.response k Z).defect a m u| ≤ E*((m:ℝ)+1+|u|)^2

def HarmonicEstimate : Prop :=
  ∃ L : ℝ, 1 ≤ L ∧ ∀ᶠ N : ℝ in atTop, ∀ᵐ k ∂brillouin,
    |k| ≤ N^(-2+1/10:ℝ) →
      J.Harmonic k (L * (Dk k^2 * log (2*N)^7 + N^(-125:ℝ))) N

variable {J} {L : ℝ}

theorem Harmonic.local_estimate (hd : 2 ≤ d) (hn : 1 ≤ N) (hl : 1 ≤ L)
    (h : J.Harmonic k (L * (Dk k^2 * log (2*N)^7 + N^(-125:ℝ))) N) :
    J.LocalEstimate (3*(1+d*sumBound d)*L) N k := by
  intro j Z m hm
  have hp := zero_lt_one.trans_le hn
  have hl' := zero_lt_one.trans_le hl
  have hg := Real.log_nonneg (show 1 ≤ 2*N by linarith)
  have hs := sumBound_nonneg d
  have hx : N * N^(-125:ℝ) = N^(-124:ℝ) := by
    nth_rw 1 [← Real.rpow_one N]
    rw [← Real.rpow_add hp]
    norm_num
  have hy : factor j ((m:ℝ)+1) ≤ 3*N := by unfold factor; split <;> linarith
  have hy' : 0 ≤ factor j ((m:ℝ)+1) := factor_pos _ (by positivity)
  let A := 1 + (d:ℝ)*sumBound d
  have ha : 0 ≤ A := by unfold A; positivity
  apply ((J.response k Z).local_bound m j hd (kernelLaw d)
    (by positivity) (h.origin j Z) (h.local_defect Z m hm)).trans
  calc
    _ = A*L*Dk k^2 * factor j (m+1) * log (2*N)^7 +
        A*L*N^(-125:ℝ) * factor j (m+1) := by unfold A; ring
    _ ≤ 3*A*L*Dk k^2 * factor j (m+1) * log (2*N)^7 +
        A*L*N^(-125:ℝ) * (3*N) := by gcongr; linarith
    _ = _ := by rw [← hx]; unfold A; ring

theorem HarmonicEstimate.derivative (hd : 2 ≤ d)
    (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0)
    (h : J.HarmonicEstimate) (C : Cutoff) :
    J.DerivativeEstimate C := by
  obtain ⟨L,hl,h⟩ := h
  have hb : 1 ≤ 3*(1 + (d:ℝ)*sumBound d)*L := by
    have h' := sumBound_nonneg d
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (le_add_of_nonneg_right (by positivity))) hl
  refine derivative_of_local hh ht hq hb ?_ C
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with N hN hn
  filter_upwards [hN] with k hk hsmall
  exact (hk hsmall).local_estimate hd hn hl

end JointRows
end Kpz.Profile.Cut
