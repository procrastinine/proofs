import Kpz.Profile.WaveSmearCommon
import Kpz.Profile.WaveCutExact
import Kpz.Profile.ScatterMixedLipschitz

/-!
# The endpoint estimate for the rectangular rows

The mixed trace of a conjugate pair is the inner product of its
transported charges in the infinite tracial space. The polynomial
bound away from equal rapidities now applies before the rapidity
integral, and the resulting endpoint estimate holds on almost every
momentum fibre for all bounded tests at once.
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


open Smear
open scoped Matrix.Norms.L2Operator

variable [IsMarkovKernel κ] {x y : ℝ}

include A in
lemma mixed_trace (hJ : J.Physical) (hq : trace q = 0) (i : RowIndex d)
    (u v : ℝ) (hx : |x| < 1) (hy : |y| < 1) :
    let R := exteriorRectangle (row_height i) (i.2+1)
    ⟪pairedCut Q i u x hx.le,pairedCut Q i v y hy.le⟫_ℂ =
      R.crossingTrace (Nat.succ_pos _) (row_height_lt i) u v x y Q := by
  intro R
  have hu := R.crossing_unitary (Nat.succ_pos _) (row_height_lt i) (Nat.succ_pos _) hx hy u v
  have he := R.local_crossing (Nat.succ_pos _) (row_height_lt i) (Nat.succ_pos _) hx hy u v
  have h := cut_pair_of_norm hu he (R.pairCharge_adjoint J.hermitian)
    (A.pairedCut_norm hJ hq i u x hx) (A.pairedCut_norm hJ hq i v y hy)
  exact h.trans (R.crossing_trace (Nat.succ_pos _) (row_height_lt i) (Nat.succ_pos _) hx hy u v Q)

include A in
lemma mixed_distance (hJ : J.Physical) (hq : trace q = 0) (i : RowIndex d)
    (u v : ℝ) (hx : |x| < 1) (hy : |y| < 1) :
    let R := exteriorRectangle (row_height i) (i.2+1)
    let W := R.crossingUnitary (Nat.succ_pos _) (row_height_lt i) u v x y
    ‖pairedCut Q i u x hx.le - pairedCut Q i v y hy.le‖ =
      normalizedHS (discrepancy W (Braid.front _ (R.pairCharge Q)) (Braid.back _ (R.pairCharge Q))) := by
  intro R W
  exact norm_cut_eq
    (R.crossing_unitary (Nat.succ_pos _) (row_height_lt i) (Nat.succ_pos _) hx hy u v)
    (R.local_crossing (Nat.succ_pos _) (row_height_lt i) (Nat.succ_pos _) hx hy u v)
    (R.pairCharge_adjoint J.hermitian)
    (A.pairedCut_norm hJ hq i u x hx) (A.pairedCut_norm hJ hq i v y hy)

include A in
theorem mixed_polynomial (hJ : J.Physical) (hq : trace q = 0) :
    ∃ C : ℝ, 1 ≤ C ∧ MixedPolynomial Q C 10 := by
  obtain ⟨C,hC,h⟩ := mixed_lipschitz d
  have hC' : 0 < C := zero_lt_one.trans_le hC
  refine ⟨1+C*‖Q‖^2,le_add_of_nonneg_right (by positivity),?_⟩
  intro i x y ε hx hy _ hε hε' u v hu _
  let R := exteriorRectangle (row_height i) (i.2+1)
  have he := h _ (i.1.val+1) (i.2+1) R (Nat.succ_pos _) (row_height_lt i) (Nat.succ_pos _)
    u v x y ε hx hy hε hε' hu Q J.traceless
  have h₁ := interior_parameter hx
  have h₂ := interior_parameter hy
  unfold cutDifference
  rw [inner_sub_left,inner_sub_right,inner_sub_right,A.mixed_trace hJ hq i u v h₁ h₁,
    A.mixed_trace hJ hq i u v h₁ h₂,A.mixed_trace hJ hq i u v h₂ h₁,
    A.mixed_trace hJ hq i u v h₂ h₂]
  refine he.trans ?_
  rw [Nat.cast_succ,show C*((i.2:ℝ)+1)^10*‖Q‖^2*|x-y|/ε =
    (C*‖Q‖^2)*((i.2:ℝ)+1)^10*(1/ε)*|x-y| by ring]
  have h₁ : 1 ≤ 1/ε := (le_div_iff₀ hε).mpr (by linarith)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity))
      (le_self_pow₀ h₁ (by decide : (10:ℕ) ≠ 0)) (by positivity) (by positivity)) (abs_nonneg _)

set_option maxHeartbeats 900000 in
theorem smearing (hJ : J.Physical) (hq : trace q = 0) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ A.Smearing C c 24 := by
  obtain ⟨C,hC,h⟩ := A.mixed_polynomial hJ hq
  exact A.smearing_of_mixed hJ hq (m := 10) hC h

end Continuation
end JointRows
end Kpz.Profile.Cut
