module

public import Quench.Protocol.MarkBounds

/-!
# Measurability and integration of unfinished traces

Coordinate estimates on a finite system give absolute integrability
of every marked product against bounded measurable sources. The
same estimates show convergence to zero of the scalar remainder
after summing over the marks.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open MeasureTheory
open scoped InnerProductSpace
open scoped Classical

variable {H κ Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ : Density H} {U : ℝ → H →ₗ[ℂ] H} {n : ℕ} {R : ℝ} {c : Profile κ}

theorem State.continuous_heat (ρ : Density H) :
    Continuous (fun p : ℂ × H => ρ.heat p.1 p.2) := by
  simp only [State.heat,spectralMap_apply]
  apply continuous_finsetSum
  intro j _
  exact ((show Continuous (fun p : ℂ × H => exp ((Real.log (ρ.weight j):ℂ)*p.1)) by
    fun_prop).mul (continuous_const.inner continuous_snd)).smul continuous_const

theorem heat_path (ρ : Density H) : PathContinuous (fun s => ρ.heat s) :=
  fun _ => ρ.continuous_heat.comp (Complex.continuous_ofReal.prodMk continuous_const)

theorem chronology_measurable [MeasurableSpace Y] [MeasurableSpace H]
    (A : Y → Fin n → H →ₗ[ℂ] H)
    (h : ∀ j (v : Y → H), Measurable v → Measurable (fun s => A s j (v s)))
    {v : Y → H} (hv : Measurable v) :
    Measurable (fun s => chronology (A s) (v s)) := by
  induction n generalizing v with
  | zero => simpa [chronology_empty] using hv
  | succ n ih =>
    simp only [chronology_first,mul_apply_eq_comp]
    exact ih (fun s j => A s j.succ) (fun j => h j.succ) (h 0 v hv)

variable [FiniteDimensional ℂ H]

section
variable [MeasurableSpace H] [BorelSpace H]

omit [FiniteDimensional ℂ H] in
theorem marked_trace_measurable (ρ : Density H) (hu : PathContinuous U)
    (A : Angles n → Fin n → H →ₗ[ℂ] H)
    (h : ∀ j (v : Angles n → H), Measurable v → Measurable (fun s => A s j (v s))) :
    Measurable (fun x => LinearMap.trace ℂ H (marked ρ x (A x) * U (firstTime x))) := by
  simp only [LinearMap.trace_eq_sum_inner _ ρ.basis,mul_apply_eq_comp,marked]
  apply Finset.measurable_sum
  intro i _
  apply (innerSL ℂ (ρ.basis i)).continuous.measurable.comp
  refine chronology_measurable _ (fun j v hv => ?_)
    (((hu (ρ.basis i)).comp (firstTime_continuous n)).measurable)
  simp only [mul_apply_eq_comp]
  exact ρ.continuous_heat.measurable.comp
    ((Complex.continuous_ofReal.comp (postGap_continuous j)).measurable.prodMk (h j v hv))

theorem BoundedField.source_measurable [Fintype κ] [MeasurableSpace Y]
    (h : BoundedField c R) (X : κ → H →ₗ[ℂ] H) {s : Y → ℝ} {v : Y → H}
    (hs : Measurable s) (hv : Measurable v) :
    Measurable (fun y => sourceMap X c (s y) (v y)) := by
  simp only [sourceMap,LinearMap.sum_apply,LinearMap.smul_apply]
  have hm : Measurable (fun y => c (s y)) :=
    measurable_pi_iff.mpr (fun i => (h.meas i).comp hs)
  have hc : Continuous (fun q : (κ → ℂ) × H => ∑ i, q.1 i • X i q.2) :=
    continuous_finsetSum _ (fun i _ => ((continuous_apply i).comp continuous_fst).smul
      ((X i).continuous_of_finiteDimensional.comp continuous_snd))
  exact hc.measurable.comp (hm.prodMk hv)

end

theorem integrable_records (hρ : ρ.Faithful) (X : κ → H →ₗ[ℂ] H) (l : Fin n → κ) :
    Integrable (records ρ X n l) := by
  let := borel H
  let : BorelSpace H := ⟨rfl⟩
  obtain ⟨D,hd⟩ := Finite.exists_le (fun j => ‖(X (l j)).toContinuousLinearMap‖)
  obtain ⟨M,hm,hu⟩ := (heat_path ρ).bound ρ
  let C := max 0 D
  have hc : 0 ≤ C := le_max_left _ _
  have hf (j : Fin n) (v : H) : ‖X (l j) v‖ ≤ C * ‖v‖ :=
    ((X (l j)).toContinuousLinearMap.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ((hd j).trans (le_max_right _ _)) (norm_nonneg _))
  have hw : Measurable (records ρ X n l) := by
    unfold records
    simp only [← marked_trace hρ]
    exact Measurable.ite (isOpen_ordered n).measurableSet
      (marked_trace_measurable ρ (heat_path ρ) (fun _ j => X (l j))
        (fun j _ hv => (X (l j)).continuous_of_finiteDimensional.measurable.comp hv))
      measurable_const
  apply ((orderEnvelope_integrable (b := 0) (by norm_num) C n).const_mul
    (Module.finrank ℂ H * M)).mono' hw.aestronglyMeasurable
  refine .of_forall fun x => ?_
  rw [records]
  split
  · rename_i ho
    rw [← marked_trace hρ]
    exact ho.marked_trace_bound hρ hc hf hu
  rw [norm_zero]
  exact mul_nonneg (by positivity) (orderEnvelope_nonneg hc _ _ _)

variable [Fintype κ]

theorem BoundedField.residual_integrable (h : BoundedField c R) (X : κ → H →ₗ[ℂ] H)
    (hρ : ρ.Faithful) (hc : PathContinuous U) (n : ℕ) :
    Integrable (residual ρ (sourceMap X c) U n) := by
  let := borel H
  let : BorelSpace H := ⟨rfl⟩
  have hw : Measurable (residual ρ (sourceMap X c) U n) :=
    Measurable.ite (isOpen_ordered n).measurableSet
      (marked_trace_measurable ρ hc (fun x j => sourceMap X c (x j))
        (fun j _ hv => h.source_measurable X (measurable_pi_apply j) hv)) measurable_const
  obtain ⟨M,hm,hu⟩ := hc.bound ρ
  exact ((orderEnvelope_integrable (b := 0) (by norm_num) (fieldRadius X R) n).const_mul
    (Module.finrank ℂ H * M)).mono' hw.aestronglyMeasurable (.of_forall (h.residual_norm X hρ hm hu))

theorem BoundedField.free_order (h : BoundedField c R) (X : κ → H →ₗ[ℂ] H)
    (hρ : ρ.Faithful) (n : ℕ) :
    (∫ x, residual ρ (sourceMap X c) (fun s => ρ.heat s) n x) =
      orderTerm (records ρ X) (insertions c) n := by
  simp only [free_distribute hρ,orderTerm]
  exact integral_finsetSum _ (fun l _ => (integrable_records hρ X l).mul_bdd
    (h.controlled.meas n l).aestronglyMeasurable (.of_forall (h.controlled.bound n l)))

theorem BoundedField.residual_summable (h : BoundedField c R) (X : κ → H →ₗ[ℂ] H)
    (hρ : ρ.Faithful) (hc : PathContinuous U) :
    Summable (fun n => ∫ x, residual ρ (sourceMap X c) U n x) := by
  obtain ⟨M,hm,hu⟩ := hc.bound ρ
  have hs : Summable (fun n => ∫ x, orderEnvelope (fieldRadius X R) 0 n x) := by
    simpa only [one_pow,mul_one] using orderEnvelope_tail (fieldRadius_nonneg X h.nonneg)
      (b := 0) (by norm_num) (R := 1) zero_le_one
  apply Summable.of_norm_bounded (hs.mul_left (Module.finrank ℂ H * M))
  intro n
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le
    ((orderEnvelope_integrable (b := 0) (by norm_num) _ _).const_mul _)
    (.of_forall (h.residual_norm X hρ hm hu))

end Quench.Protocol
end
