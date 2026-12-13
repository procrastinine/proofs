import Kpz.Profile.WaveContactInterpolation
import Kpz.Profile.WaveSmearPhysical
import Kpz.Profile.WaveContactModel
import Kpz.Profile.ScatterPairedGap
import Kpz.Profile.ScatterTransport
import Kpz.Profile.WaveLagRate

/-!
# Translated cut vectors across the analytic strip

At a fixed rapidity a translated charge can be tested on any vector
supported to the left of the cut. The averaged channel gives uniform
exponential decay. When the two shifts coalesce, interpolation in the
strip recovers their separation as an additional factor.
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

variable [IsMarkovKernel κ]

namespace JointRows

lemma probe_norm_le (J : JointRows hS q Q κ) : ‖Q‖ ≤ d := by
  refine (operator_le_hn Q).trans ?_
  apply (pow_le_pow_iff_left₀ (hn_nonneg _) (by positivity) two_ne_zero).mp
  rw [hn_sq,J.normalized_square,Complex.natCast_re]
  exact le_self_pow₀ (by exact_mod_cast (NeZero.one_le : 1 ≤ d)) (by decide)

variable (J : JointRows hS q Q κ)

include J in
lemma channel_decay (i : RowIndex d) (hs : d ≤ i.2+1)
    (u t : ℝ) (ht : |t| ≤ 1) (l : ℕ) :
    let s := (i.2:ℝ)+1
    let R := exteriorRectangle (row_height i) (i.2+1)
    let G := R.pairedAsGate (Nat.succ_pos _) (row_height_lt i) (Nat.succ_pos _) u t ht
    normalizedHS ((averageChannel G)^[l] (R.pairCharge Q)) ≤
      4*s^5*exp (-(l:ℝ)/(10048*(s+|u|)^2)) := by
  intro s R G
  let a := i.1.val+1
  have hsd : (d:ℝ) ≤ s := by unfold s; exact_mod_cast hs
  have hda : (a:ℝ) ≤ d := by exact_mod_cast (row_height i)
  have hw : 0 < halfWidth a (i.2+1) :=
    zero_lt_one.trans_le (width_ge_one (Nat.succ_pos _) (Nat.succ_pos _))
  have hw' : halfWidth a (i.2+1) ≤ s := by
    rw [halfWidth,Nat.cast_succ]
    change (s+(a:ℝ))/2 ≤ s
    linarith
  refine (R.paired_decay (Nat.succ_pos _) (row_height_lt i) (Nat.succ_pos _) u t ht
    Q J.traceless l).trans ?_
  apply mul_le_mul _ _ (exp_pos _).le (by positivity)
  · calc
      _ ≤ s^3 * (4*s) * s := by
        have hQ := J.probe_norm_le.trans hsd
        gcongr
      _ = 4*s^5 := by ring
  · apply exp_le_exp.mpr
    rw [neg_div,neg_div,neg_le_neg_iff]
    gcongr

end JointRows

def stripVector (Q : Matrix (Fin d) (Fin d) ℂ) (i : RowIndex d) (u t : ℝ) : Hs d :=
  if h : |t| < 1 then pairedCut Q i u t h.le else 0

lemma stripVector_eq (Q : Matrix (Fin d) (Fin d) ℂ) (i : RowIndex d) (u t : ℝ)
    (ht : |t| < 1) : stripVector Q i u t = pairedCut Q i u t ht.le :=
  by simp only [stripVector, ht, ↓reduceDIte]

namespace JointRows

variable (J : JointRows hS q Q κ)

include J in
lemma stripVector_norm (i : RowIndex d) (hs : d ≤ i.2+1) (u t : ℝ)
    (ht : t ∈ Ioo (-1:ℝ) 1) : ‖stripVector Q i u t‖ ≤ 4*((i.2:ℝ)+1)^5 := by
  rw [stripVector_eq _ _ _ _ (abs_lt.mpr ht)]
  have h := J.channel_decay i hs u t (abs_lt.mpr ht).le 0
  simp only [Function.iterate_zero_apply,Nat.cast_zero,neg_zero,zero_div,exp_zero,mul_one] at h
  exact (norm_bn_le _ 0).trans h

include J in
lemma lag_stripVector (i : RowIndex d) (hs : d ≤ i.2+1) (u t : ℝ)
    (ht : t ∈ Ico (0:ℝ) 1) (l : ℕ) {w : Hs d} (hw : w ∈ HL (Iic 0)) :
    let s := (i.2:ℝ)+1
    ‖⟪averaged w l,stripVector Q i u t⟫_ℂ‖ ≤
      ‖w‖*(4*s^5)*exp (-(l:ℝ)/(10048*(s+|u|)^2)) := by
  intro s
  rw [stripVector_eq _ _ _ _ (Smear.interior_parameter ht),pairedCut]
  rw [inner_averaged_bn _ _ hw,mul_assoc]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    ((norm_bn_le _ 0).trans (J.channel_decay i hs u t (Smear.interior_parameter ht).le l))
    (norm_nonneg _))

end JointRows
end Kpz.Profile.Cut
