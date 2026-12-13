import Kpz.Profile.WaveContactLocal
import Kpz.Profile.WaveContactUniversal

/-!
# Uniform angular lift of the exchanged charge

For almost every fixed momentum the estimates are simultaneous in
the rapidity and both imaginary shifts. The angular penalty has no
dependence on the distance to the edge. The defect of the continuous
lift costs a single logarithm of that distance at small momenta.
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


variable [IsMarkovKernel κ]

open Angle

theorem contact_bounds (hJ : J.Physical) (hq : trace q = 0)
    {i : RowIndex d} (hs : d ≤ i.2+1) {δ : ℝ} (hδ : 0 < δ) (hD : LocalDifference Q i δ) :
    ∀ᵐ k ∂brillouin, ∀ u T : ℝ, 0 ≤ T → T < 1 →
      let s := (i.2:ℝ)+1
      let U := s+|u|
      let L := log (2*s)
      let M := -log (1-T)
      let B := contactFactor d s u (Dk k)
      let P := ∫ w, A.penalty (k,w) i u T ∂κ k
      let E := ∫ w, |Angle.defect (A.H (k,w) i u T)| ∂κ k
      Integrable (fun w => Angle.defect (A.H (k,w) i u T)) (κ k) ∧
        P ≤ 5*10^15*B*(L+log δ^2/12) ∧
        (Dk k^2 < contactRate s u → E ≤ 6*10^15*B*(L+log δ^2/12+M)) ∧
        E ≤ 500*(L+M+Dk k^2*U^2)*M ∧
        (contactRate s u ≤ Dk k^2 → E ≤ 10^9*Dk k^2*U^2*L*(L+M)*M) ∧
        (Dk k^2 < contactRate s u → P+E ≤ 10^16*B*(L+log δ^2/12+42/100*M)) := by
  filter_upwards [A.contact_local hJ hq hs hD,A.row_energy hJ]
    with k hk he u T hT hT' s U L M B P E
  have hd : (2:ℝ) ≤ d := by exact_mod_cast S.two_le
  have hs' : 2 ≤ s := by unfold s; exact_mod_cast S.two_le.trans hs
  have hL : 1 ≤ L := contact_log hs'
  have hM : 0 ≤ M := neg_nonneg.mpr (log_nonpos (by linarith) (by linarith))
  have hB : 0 ≤ B := contactFactor_nonneg hd hs' u (Dk k)
  have hQ : 1 ≤ L+log δ^2/12 := by linarith [sq_nonneg (log δ)]
  obtain ⟨hi,hf⟩ := A.contact_universal hs (he i) u T hT hT'
  change E ≤ 500*(L+M+Dk k^2*U^2)*M at hf
  have small (h : Dk k^2 < contactRate s u) := (hk u h).bound (by positivity) hL hδ hT hT'
      (fun t => (A.measurable_H i u t).comp measurable_prodMk_left)
      (fun w => A.continuous_H (k,w) i u hT') (fun w => A.H_zero (k,w) i u)
  refine ⟨hi,?_,?_,hf,fun h => hf.trans (outside_defect hs' hM h),?_⟩
  · rcases le_or_gt (contactRate s u) (Dk k^2) with h|h
    · have h₂ : P ≤ 2 := by
        simpa [P] using integral_mono (A.penalty_integrable i u T k)
          (integrable_const (2:ℝ)) (fun w => A.penalty_le (k,w) i u T)
      have h₁ : 1 ≤ 1200000*B := by
        have hh : 1 ≤ (d:ℝ)*log (2*d) :=
          one_le_mul_of_one_le_of_one_le (by linarith) (contact_log hd)
        have hv := outside_rate hs' h
        refine (one_le_mul_of_one_le_of_one_le hh hv).trans_eq ?_
        unfold B contactFactor
        ring
      linarith [le_mul_of_one_le_right hB hQ]
    have hv := small h
    exact hv.2.1.trans (by
      change 13/2*(7*10^14*B)*(L+log δ^2/12) ≤ _
      linarith [le_mul_of_one_le_right hB hQ])
  · intro h
    have hv := small h
    refine hv.2.2.trans ?_
    change 31/4*(7*10^14*B)*(L+log δ^2/12)+6*(7*10^14*B)*M ≤ _
    linarith [le_mul_of_one_le_right hB hQ,mul_nonneg hB hM]
  · intro h
    have hv := small h
    refine (add_le_add hv.2.1 hv.2.2).trans ?_
    change 13/2*(7*10^14*B)*(L+log δ^2/12)+(31/4*(7*10^14*B)*(L+log δ^2/12)+6*(7*10^14*B)*M) ≤ _
    linarith [le_mul_of_one_le_right hB hQ,mul_nonneg hB hM]

end Continuation
end JointRows
end Kpz.Profile.Cut
