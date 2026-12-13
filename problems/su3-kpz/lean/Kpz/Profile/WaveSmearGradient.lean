import Kpz.Profile.WaveSmearBound

/-!
# A gradient identity for the integrated row

The integral of the difference of two rows, acting on the site
charge, is a spatial difference of the integrated cut. The latter
is centred, including when one of the shifts is on the boundary.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut.Smear

open Real Set

variable {a b B η : ℝ}

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {i : RowIndex d} {M ρ t y : ℝ} {f : ℝ → ℂ}

def rowDifference (q : Matrix (Fin d) (Fin d) ℂ) (i : RowIndex d) (u t : ℝ)
    (ht : |t| ≤ 1) :=
  pairedRows i u t ht (qv q 0) - pairedRows i u 1 (by simp) (qv q 0)

theorem Window.row_integrable (hw : Window a b M f) (ht : |t| ≤ 1)
    (q : Matrix (Fin d) (Fin d) ℂ) (i : RowIndex d) :
    IntegrableOn (fun u => f u • rowDifference q i u t ht) (Icc a b) := by
  have hs := hw.measurable.stronglyMeasurable.smul
    ((pairedRows_measurable i t ht (qv q 0)).sub (pairedRows_measurable i 1 (by simp) (qv q 0)))
  refine (integrable_const (‖qv q 0‖ + ‖qv q 0‖)).mono' hs.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  rw [norm_smul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hw.size _ hu)).trans ?_
  exact (norm_sub_le _ _).trans (add_le_add (Gate.norm_Trow_apply_le _ _) (Gate.norm_Trow_apply_le _ _))

theorem Rate.gradient (hr : Rate q i M B ρ) (hw : Window a b M f) (ht : |t| ≤ 1)
    (hq : trace q = 0) :
    let z := ∫ u in Icc a b, f u • cutDifference q i u t 1 ht (by simp)
    z ∈ H0 ∧
    0 - (∫ u in Icc a b, f u • rowDifference q i u t ht) = z - Sh (-1) z := by
  intro z
  let x (u : ℝ) := f u • cutDifference q i u t 1 ht (by simp)
  let T := (Sh (-1) : Hs d ≃ₗᵢ[ℂ] Hs d).toLinearIsometry.toContinuousLinearMap
  have hi : IntegrableOn x (Icc a b) := hr.weighted_integrable hw ht (by simp)
  constructor
  · rw [mem_H0,← inner_ew_left]
    unfold z
    rw [← integral_inner hi]
    refine integral_eq_zero_of_ae ?_
    filter_upwards with u
    rw [inner_ew_left]
    exact mem_H0.mp (Submodule.smul_mem _ _ (Submodule.sub_mem _
      (pairedCut_centered hq _ _ _ _) (pairedCut_centered hq _ _ _ _)))
  · change _ = (∫ u in Icc a b, x u) - T (∫ u in Icc a b, x u)
    rw [← T.integral_comp_comm hi,← integral_sub hi (T.integrable_comp hi),zero_sub,
      ← integral_neg]
    refine integral_congr_ae (.of_forall fun u => ?_)
    change -(f u • rowDifference q i u t ht) = x u - Sh (-1) (x u)
    unfold x
    rw [← smul_neg,rowDifference,neg_sub,cutDifference_gradient,map_smul,smul_sub]

end Kpz.Profile.Cut.Smear
