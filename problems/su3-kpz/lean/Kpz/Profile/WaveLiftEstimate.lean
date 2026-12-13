import Kpz.Profile.WaveAngleBoundary
import Kpz.Profile.WaveAngleLogRate
import Kpz.Profile.WavePenalty
import Kpz.Profile.WaveEnergyRows

/-!
# The angular lift up to the strip boundary

The complex row estimate controls the cost of lifting an angle from
its sine. Together with decay of the cut autocorrelations this yields
a bound uniform in every parameter except the distance to the edge
of the strip, where there is a squared logarithmic loss.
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
namespace Continuation

variable {J : JointRows hS q Q κ} (A : J.Continuation)


variable [IsMarkovKernel κ] {B c : ℝ}

def LiftBound (C k : ℝ) : Prop :=
  ∀ (i : RowIndex d) (u t : ℝ), 0 ≤ t → t < 1 →
    let s := (i.2:ℝ)+1
    (∫ w, A.penalty (k,w) i u t ∂κ k) ≤ C * Dk k^2 * (s+|u|)^2 * log (2*s)^5 ∧
    Integrable (fun w => Angle.defect (A.H (k,w) i u t)) (κ k) ∧
    (∫ w, |Angle.defect (A.H (k,w) i u t)| ∂κ k) ≤
      C * Dk k^2 * (s+|u|)^2 * log (2*s)^5 * (log (2*s/(1-t)))^2

theorem lift_estimate (hJ : J.Physical) (hq : trace q = 0) (hc : 0 < c) (hc' : c ≤ 1)
    (hB : 0 ≤ B)
    (hb : ∀ (i : RowIndex d) (u t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) (l : ℕ),
      let s := (i.2:ℝ)+1
      let z := cutDifference Q i u 0 t (by simp) (by rw [abs_of_nonneg ht.1]; exact ht.2.le)
      ‖⟪z,averaged z l⟫_ℂ‖ ≤ B*(1+log s)^4 / (1 + c/((s+|u|)^2*(1+log s)))^l) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ k ∂brillouin, A.LiftBound C k := by
  let K₀ := (2+8*π*B)/c
  have hp : 0 < K₀ := by unfold K₀; positivity
  have hB₀ := Innovation.complexBound_nonneg Q
  let C := 8*(18*K₀+128*Innovation.complexBound Q)*3^4
  refine ⟨C, by unfold C; positivity, ?_⟩
  let R := fun i : RowIndex d => B*(1+log ((i.2:ℝ)+1))^4
  have hr (i) : 0 ≤ R i := by unfold R; positivity
  filter_upwards [A.row_energy hJ, A.penalty_all hJ hq hc hc' hr hb] with k he hk i u t ht ht'
  intro s
  let K := (2+8*π*(B*(1+log s)^4))/c
  have hK : 0 < K := by unfold K; positivity
  have hs : 1 ≤ s := by unfold s; simp
  have hL := Angle.log_scale hs
  have hL' : 0 < log (2*s) := by linarith [hL.1]
  have hC : 3*K ≤ C*log (2*s)^4 ∧
      8*(18*K +128*Innovation.complexBound Q) ≤ C*log (2*s)^4 := by
    unfold K C K₀
    rw [← mul_assoc (8*π) B]
    exact Angle.weighted_constants hs hc (by positivity) hB₀
  constructor
  · refine (hk i u t ⟨ht,ht'⟩).trans ?_
    calc
      _ ≤ K * Dk k^2 * (s+|u|)^2 * (3*log (2*s)) :=
        mul_le_mul_of_nonneg_left hL.2 (by positivity : 0 ≤ K * Dk k^2 * (s+|u|)^2)
      _ = 3*K * Dk k^2 * (s+|u|)^2 * log (2*s) := by ring
      _ ≤ (C*log (2*s)^4) * Dk k^2 * (s+|u|)^2 * log (2*s) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC.1 (sq_nonneg _)) (sq_nonneg _)) hL'.le
      _ = _ := by ring
  · obtain ⟨hi,h⟩ := A.lift_boundary (he i) (by positivity) u ht ht'
      (fun y hy => hk i u y ⟨hy.1.le,hy.2.trans_lt ht'⟩)
    refine ⟨hi,(h.trans (Angle.lift_rate hs ht ht' hK.le hB₀)).trans ?_⟩
    calc
      _ ≤ (C*log (2*s)^4) * Dk k^2 * (s+|u|)^2 * log (2*s) * log (2*s/(1-t))^2 := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC.2 (sq_nonneg _))
            (sq_nonneg _)) hL'.le) (sq_nonneg _)
      _ = _ := by ring

end Continuation
end JointRows
end Kpz.Profile.Cut
