import Kpz.Profile.WaveContactLag

/-!
# A uniform off-diagonal bound at fusion

The mixed trace loses a single inverse power of the rapidity
separation. Its polynomial dependence on the width can be kept
separate from this factor, so the fourth power of the target
accuracy suffices as the distance to the strip edge.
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


open scoped Matrix.Norms.L2Operator

namespace Smear

open Braid

lemma coefficient {d : ℕ} {s : ℝ} (hd : 2 ≤ d) (hs : (d:ℝ) ≤ s) :
    2*mixedFactor d*s^10*s^2 ≤ ((2*s)^16)^2 := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hu := hd'.trans hs
  have hp : 0 < s := by linarith
  have hF : spinFactor d ≤ 2*s^3 := by
    unfold spinFactor
    calc
      _ ≤ s^2*(2*s) := by
        have := show 1+(d:ℝ) ≤ 2*s by linarith
        gcongr
      _ = _ := by ring
  have hG : (64+32*(d:ℝ))*d+1 ≤ 65*s^2 := by
    calc
      _ ≤ (64*s)*s+1 := by
        have := show 64+32*(d:ℝ) ≤ 64*s by linarith
        gcongr
      _ ≤ _ := by nlinarith
  have hF' : 0 ≤ spinFactor d := by unfold spinFactor; positivity
  unfold mixedFactor
  calc
    _ ≤ 2*(34*(2*s^3)^2*(65*s^2)^4)*s^10*s^2 := by gcongr
    _ ≤ (2:ℝ)^32*(s^26*2^6) := by
      have h : 0 ≤ s^26 := by positivity
      linarith
    _ ≤ (2:ℝ)^32*(s^26*s^6) := by gcongr
    _ = _ := by ring

lemma edge_loss {η t y : ℝ} (he : 0 < η) (hty : t ≤ y)
    (hy : y ≤ 1) (h : 1-t ≤ η^4) :
    |t-y|/η^2 ≤ η^2 := by
  rw [div_le_iff₀ (by positivity : 0 < η^2),abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hty)]
  linarith

end Smear

namespace JointRows
namespace Continuation

variable {J : JointRows hS q Q κ} (A : J.Continuation)


variable [IsMarkovKernel κ]

open Smear

include A in
theorem fusion_separation (hJ : J.Physical) (hq : trace q = 0)
    {i : RowIndex d} (hs : d ≤ i.2+1) {η t : ℝ} (ht : t ∈ Ico (0:ℝ) 1)
    (he : 0 < η) (he' : η ≤ 1) (h : 1-t ≤ η^4) :
    Separated Q i t ((2*((i.2:ℝ)+1))^16) η ht := by
  intro y hy hty u v hu hv
  let R := exteriorRectangle (row_height i) (i.2+1)
  let s := (i.2:ℝ)+1
  have hs' : (d:ℝ) ≤ s := by unfold s; exact_mod_cast hs
  have hh : ‖Q‖ ≤ s := J.probe_norm_le.trans hs'
  have h₁ := interior_parameter ht
  have h₂ := interior_parameter hy
  have hm (b : ℝ) (hb : |b| < 1) :=
    R.crossingTrace_lipschitz (Nat.succ_pos _) (row_height_lt i) (Nat.succ_pos _) hb
      ht hy (by positivity : 0 < η^2) (pow_le_one₀ he.le he')
      (u := u) (v := v) (Or.inl hu) J.traceless
  unfold cutDifference
  rw [inner_sub_left,inner_sub_right,inner_sub_right,A.mixed_trace hJ hq i u v h₁ h₁,
    A.mixed_trace hJ hq i u v h₁ h₂,A.mixed_trace hJ hq i u v h₂ h₁,
    A.mixed_trace hJ hq i u v h₂ h₂]
  refine (norm_sub_le _ _).trans ((add_le_add (hm t h₁) (hm y h₂)).trans ?_)
  have hs₁ := mixedFactor_nonneg d
  rw [Nat.cast_succ]
  calc
    _ = 2*mixedFactor d*s^10*‖Q‖^2 * (|t-y|/η^2) := by unfold s; ring
    _ ≤ 2*mixedFactor d*s^10*s^2 * η^2 := by
      have hη := edge_loss he hty hy.2.le h
      gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right (Smear.coefficient S.two_le hs') (sq_nonneg _)

end Continuation
end JointRows
end Kpz.Profile.Cut
