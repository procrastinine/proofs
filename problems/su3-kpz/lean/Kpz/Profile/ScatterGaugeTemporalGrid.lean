import Kpz.Profile.WaveBand
import Kpz.Profile.ScatterGaugeTemporalAverage
import Kpz.Profile.ScatterQuantumLaw

/-!
# The quantum time phase on the unit grid

For a time scale M the grid has mesh 1/M in width. The rapidity
variable is also rescaled by M. The two changes of variables leave
the cubic power of M in the time generator.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Shear
open Scatter Scatter.Cell Cut Contact Contact.Scales Optical

variable {d n m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η N M T u x t k s B : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
  {C : Cutoff} {a : Fin (d-1)} {p : Place}
  {e : Fin m → ℝ} {i : Fin m}

def gridWeight (C : Cutoff) (a : Fin (d-1)) (M : ℝ) (p : Place) :=
  scaledWeight C d (height a) 1 1 M p.1 p.2

def phaseIntegral (J : JointRows hS q Q κ) (a : Fin (d-1))
    (M : ℝ) (g : Place → ℝ) (w : ℝ × Ω) :=
  ∫ p in upper, g p * J.phase w (timeMark a M p)

lemma phaseIntegral_measurable (J : JointRows hS q Q κ) (a : Fin (d-1))
    (M : ℝ) {g : Place → ℝ} (hg : Measurable g) :
    Measurable (phaseIntegral J a M g) := by
  have hm : Measurable (fun w : (ℝ × Ω) × Place => g w.2 *
      J.phase w.1 (timeMark a M w.2)) :=
    (hg.comp measurable_snd).mul (J.measurable_phase.comp
      (measurable_fst.prodMk ((measurable_timeMark a M).comp measurable_snd)))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

lemma phaseIntegral_exists (J : JointRows hS q Q κ) (a : Fin (d-1))
    (M : ℝ) {g : Place → ℝ} (hg : IntegrableOn g upper) (w : ℝ × Ω) :
    IntegrableOn (fun p => g p*J.phase w (timeMark a M p)) upper := by
  have hm : Measurable (fun p => J.phase w (timeMark a M p)) :=
    J.measurable_phase.comp (measurable_const.prodMk (measurable_timeMark a M))
  refine hg.abs.mono' (hg.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    (.of_forall fun p => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (J.phase_bound _ _)

lemma grid_zone (hM : 4 ≤ M) (h : gridWeight C a M p ≠ 0) : p ∈ zone := by
  have hm : 0 < M := by linarith
  have hr : p.1 ∈ Cell.band 1 M := by
    by_contra hn
    exact h (off_band C d (height a) 1 zero_lt_one hm (by linarith) hn p.2).1
  have hu : 2/M ≤ 1/2 := (div_le_iff₀ hm).mpr (by linarith)
  exact ⟨by linarith [hr.1],by linarith [hr.2]⟩

lemma grid_zero (C : Cutoff) (a : Fin (d-1)) (hM : 8 ≤ M)
    (h : ⌊M*p.1⌋₊ = 0) : gridWeight C a M p = 0 := by
  by_contra hn
  have h₁ := (width_range (grid_zone (by linarith : 4 ≤ M) hn) hM).1
  omega

lemma grid_value (J : JointRows hS q Q κ) (C : Cutoff) (a : Fin (d-1))
    (hM : 8 ≤ M) (w : ℝ × Ω)
    {g : Contact.Mark d → ℝ} (hg : Integrable g (rowMeasure d))
    (he : ∀ r, g r = M^3*(density C 1 M r * J.phase w r)) :
    phaseIntegral J a M (gridWeight C a M) w =
      ∑ k ∈ Finset.range ⌊3*M⌋₊, ∫ v, g ((a,k),v) := by
  have hm : 0 < M := by linarith
  rw [phaseIntegral,setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => by
    rw [grid_zero C a hM (Nat.floor_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hm.le
      (not_lt.mp (show ¬ 0 < p.1 from hp)))),zero_mul])]
  have hi : ∀ i, Integrable (fun v => g (i,v)) := by
    unfold rowMeasure at hg
    exact Measure.ae_count_iff.mp hg.prod_right_ae
  refine grid_integral hm (fun k v => g ((a,k),v)) (fun k => hi _) ?_ ?_ ?_
  · intro k hk v
    have hz : density C 1 M ((a,k),v) = 0 := by
      by_contra hn
      exact not_lt_of_ge hk (Finset.mem_range.mp (Finset.mem_product.mp
        (mem_rowSupport (by linarith : 1 ≤ M) (density_support (by linarith) hn))).2)
    rw [he,hz,zero_mul,mul_zero]
  · intro p hp
    rw [grid_zero C a hM hp,zero_mul]
  intro p k hk
  simp only [he,gridWeight,scaledWeight,one_mul,Fin.val_one,timeMark,hk,
    Nat.add_sub_cancel,Cut.density,height,Nat.cast_add,Nat.cast_one]
  ring

set_option maxHeartbeats 600000 in
theorem grid_identity (J : JointRows hS q Q κ) (hb : UniformBounds C d B) (hM : 8 ≤ M)
    (w : ℝ × Ω) :
    (∑ a : Fin (d-1), phaseIntegral J a M (gridWeight C a M) w) =
      M^3*J.band C 1 M w := by
  let g := fun r : Contact.Mark d => M^3*(density C 1 M r * J.phase w r)
  have hi : Integrable g (rowMeasure d) :=
    (J.phase_integrable hb (by linarith : 4 ≤ M) 1 w).const_mul _
  have hz (i : RowIndex d) (hs : (i.2:ℝ)+1 ∉ Icc (M-1) (2*M+1)) :
      (∫ v, g (i,v)) = 0 := by
    have he (v) : density C 1 M (i,v) = 0 :=
      not_ne_iff.mp fun hn => hs (density_support (C := C) (j := 1) (z := (i,v)) (by linarith : 4 ≤ M) hn)
    simp [g,he]
  rw [JointRows.band,Cut.weighted,←integral_const_mul]
  change _ = ∫ r, g r ∂rowMeasure d
  rw [row_integral hi,(row_sum (by linarith : 1 ≤ M) hz).tsum_eq,rowSupport,Finset.sum_product]
  exact Finset.sum_congr rfl fun a _ => grid_value J C a hM w hi (fun _ => rfl)

end Kpz.Profile.Gauge.Shear
