module

public import Quench.Bethe.Companion

/-!
# Differentiating two absolutely convergent trigonometric integrals
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Bethe

open MeasureTheory Set Real
open scoped ComplexConjugate


namespace Strip

variable {a b : ℝ}

theorem sech_row : Integrable (fun x : ℝ => (cosh x)⁻¹) := by
  simpa only [one_mul] using sech_integrable one_pos

theorem wave_cont (hb : |b| < π) : Continuous (wave b) :=
  continuous_iff_continuousAt.mpr fun x => (wave_deriv hb x).continuousAt

theorem companion_cont (hb : |b| < π) : Continuous (companion b) :=
  continuous_iff_continuousAt.mpr fun x => (companion_deriv hb x).continuousAt

theorem wave_int (hb : |b| < π) : Integrable (wave b) :=
  (sech_row.const_mul _).mono' (wave_cont hb).aestronglyMeasurable
    (.of_forall (wave_bound hb le_rfl))

theorem companion_int (hb : |b| < π) : Integrable (companion b) :=
  (sech_row.const_mul _).mono' (companion_cont hb).aestronglyMeasurable
    (.of_forall (companion_bound hb le_rfl))

theorem slope_int (hb : |b| < π) : Integrable (slope b) := by
  have hc : Continuous (slope b) := by
    unfold slope
    fun_prop (disch := intro x; exact (sq_pos_of_pos (denom hb x)).ne')
  exact (sech_row.const_mul _).mono' hc.aestronglyMeasurable
    (.of_forall (slope_bound hb le_rfl))

theorem tilt_int (hb : |b| < π) : Integrable (tilt b) := by
  have hc : Continuous (tilt b) := by
    unfold tilt
    fun_prop (disch := intro x; exact (sq_pos_of_pos (denom hb x)).ne')
  exact (sech_row.const_mul _).mono' hc.aestronglyMeasurable
    (.of_forall (tilt_bound hb le_rfl))

theorem residual_int : Integrable residual :=
  sech_row.mono' (by unfold residual; fun_prop) (.of_forall residual_bound)

theorem times_cos {f : ℝ → ℝ} (hf : Integrable f) (t : ℝ) :
    Integrable (fun u => f u * cos (t*u)) := hf.mul_bdd (by fun_prop)
      (c := 1) (.of_forall fun _ => abs_cos_le_one _)

theorem times_sin {f : ℝ → ℝ} (hf : Integrable f) (t : ℝ) :
    Integrable (fun u => f u * sin (t*u)) := hf.mul_bdd (by fun_prop)
      (c := 1) (.of_forall fun _ => abs_sin_le_one _)

private theorem room (hb : |b| < π) : ∃ a : ℝ, |a| < π ∧ {u : ℝ | |u| ≤ |a|} ∈ 𝓝 b := by
  obtain ⟨a,ha,he⟩ := exists_between hb
  rw [← abs_of_pos ((abs_nonneg b).trans_lt ha)] at he
  exact ⟨a,he, (continuous_abs.continuousAt.eventually
    (gt_mem_nhds (ha.trans_le (le_abs_self _)))).mono fun _ h => h.le⟩

def W (t b : ℝ) := ∫ x, wave b x * cos (t*x)
def U (t b : ℝ) := ∫ x, companion b x * sin (t*x)

theorem W_deriv (hb : |b| < π) (t : ℝ) :
    HasDerivAt (W t) (∫ x, tilt b x * cos (t*x)) b := by
  obtain ⟨a,ha,hs⟩ := room hb
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u x => wave u x * cos (t*x)) (F' := fun u x => tilt u x * cos (t*x))
    hs (eventually_mem_set.mpr hs |>.mono fun u hu =>
      (times_cos (wave_int (lt_of_le_of_lt hu ha)) t).aestronglyMeasurable)
    (times_cos (wave_int hb) t) (times_cos (tilt_int hb) t).aestronglyMeasurable
    (.of_forall fun x u hu => by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (show ‖cos (t*x)‖ ≤ 1 from abs_cos_le_one _)).trans (tilt_bound ha hu x))
    (sech_row.const_mul (2/(gap a)^2))
    (.of_forall fun x u hu => (wave_tilt (lt_of_le_of_lt hu ha) x).mul_const _)).2

theorem U_deriv (hb : |b| < π) (t : ℝ) :
    HasDerivAt (U t) (∫ x, -slope b x * sin (t*x)) b := by
  obtain ⟨a,ha,hs⟩ := room hb
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u x => companion u x * sin (t*x)) (F' := fun u x => -slope u x * sin (t*x))
    hs (eventually_mem_set.mpr hs |>.mono fun u hu =>
      (times_sin (companion_int (lt_of_le_of_lt hu ha)) t).aestronglyMeasurable)
    (times_sin (companion_int hb) t) (times_sin (slope_int hb).neg t).aestronglyMeasurable
    (.of_forall fun x u hu => by
      rw [norm_mul,norm_neg]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (show ‖sin (t*x)‖ ≤ 1 from abs_sin_le_one _)).trans (slope_bound ha hu x))
    (sech_row.const_mul ((gap a ^ 2)⁻¹))
    (.of_forall fun x u hu => (companion_tilt (lt_of_le_of_lt hu ha) x).mul_const _)).2

end Strip

end Quench.Bethe
end
