import Kpz.Profile.ScatterGaugeTemporalError
import Kpz.Profile.ScatterGaugeParameter

/-!
# Averaging the signed temporal increment

The bound for the shifted time law is first integrated at each
height. Its dependence on the number of cutoffs and their maximum is
unchanged by the integral in rapidity.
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

lemma measurable_timeMark (a : Fin (d-1)) (M : ℝ) : Measurable (timeMark a M) := by
  unfold timeMark
  fun_prop

lemma measurable_variance (a : Fin (d-1)) (M : ℝ) :
    Measurable (fun p => markVariance (timeMark a M p)) :=
  (measurable_of_countable
    (fun i : RowIndex d => rowVariance d (i.1.val+1) (i.2+1))).comp
    (measurable_timeMark a M).fst

lemma measurable_shearRaw (J : JointRows hS q Q κ) (C : Cutoff) (a : Fin (d-1))
    (e : Fin m → ℝ) (N s : ℝ) :
    Measurable (Function.uncurry (shearRaw J C a e N s)) := by
  change Measurable (fun w : Place × ℝ × Ω => shearRaw J C a e N s w.1 w.2)
  simp only [shearRaw,raw,Fintype.sum_unique,temporalMarks,temporalCoeffs]
  apply Finset.measurable_fun_sum
  intro i _
  have hF := J.measurable.comp
    (measurable_snd.prodMk ((measurable_timeMark a (N*e i)).comp measurable_fst) :
      Measurable (fun z : Place × ℝ × Ω => (z.2,timeMark a (N*e i) z.1)))
  have hG := measurable_variance a (N*e i)
  have hR := residual_measurable C d (e i) s
  simp_rw [Abel.phase_exp]
  refine Measurable.mul ?_ (Measurable.sub (Measurable.mul ?_ (measurable_const.sub hF)) ?_)
  · have hh : Measurable (fun z : Place × ℝ × Ω => residual C d (e i) s z.1) := hR.comp measurable_fst
    exact Complex.measurable_ofReal.comp (((hh.mul (by fun_prop)).mul (hG.comp measurable_fst)).div_const _)
  · exact (Complex.measurable_ofReal.comp (hG.comp measurable_fst)).inv
  fun_prop

def averageRaw (J : JointRows hS q Q κ) (C : Cutoff) (a : Fin (d-1))
    (e : Fin m → ℝ) (N s : ℝ) (w : ℝ × Ω) :=
  ∫ p, (shearRaw J C a e N s p w).im ∂reference

lemma average_kernel {r : Place → ℝ × Ω → ℂ} {A : ℝ → ℝ}
    (hm : Measurable (Function.uncurry r)) (hA : Measurable A)
    (h : ∀ p ∈ zone, (∀ k, Integrable (fun z => ‖r p (k,z)‖^2) (κ k)) ∧
      ∀ᵐ k ∂brillouin, |k| ≤ T/N^2 → (∫ z, ‖r p (k,z)‖^2 ∂κ k) ≤ A k) :
    ∀ᵐ k ∂brillouin, |k| ≤ T/N^2 →
      (∫ z, (∫ p, (r p (k,z)).im ∂reference)^2 ∂κ k) ≤ (reference.real univ)^2 * A k := by
  have hi : Measurable (fun w : ℝ × Place =>
      ∫ z, ‖r w.2 (w.1,z)‖^2 ∂κ w.1) := by
    let ρ : Kernel (ℝ × Place) Ω := κ.comap Prod.fst measurable_fst
    change Measurable (fun w : ℝ × Place => ∫ z, ‖r w.2 (w.1,z)‖^2 ∂ρ w)
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_kernel_prod_right
    exact ((hm.norm.pow_const 2).comp ((measurable_snd.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable
  have ha : ∀ᵐ k ∂brillouin, ∀ᵐ p ∂reference,
      |k| ≤ T/N^2 → (∫ z, ‖r p (k,z)‖^2 ∂κ k) ≤ A k := by
    apply (Measure.ae_ae_comm (p := fun k p =>
      |k| ≤ T/N^2 → (∫ z, ‖r p (k,z)‖^2 ∂κ k) ≤ A k) ?_).mpr
    · filter_upwards [reference_zone] with p hp
      exact (h p hp).2
    simp only [imp_iff_not_or]
    exact (measurableSet_le measurable_fst.abs measurable_const).compl.union
      (measurableSet_le hi (hA.comp measurable_fst))
  filter_upwards [ha] with k hk hk'
  refine average_bound (f := fun p z => r p (k,z))
    (hm.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))) ?_
  filter_upwards [hk,reference_zone] with p hb hp
  exact ⟨(h p hp).1 k,hb hk'⟩

lemma average_error (a : Fin (d-1)) (f : Family e η) (hB : Envelope C d B)
    (hs : |s| ≤ 1) (hn : 0 < N)
    (hM : ∀ i, 8 ≤ N*e i ∧ (d:ℝ) ≤ N*e i) (j : Fin n)
    (J : JointRows hS (S.V.T j) (normalizedProbe (S.V.T j)) κ) (T : ℝ) :
    ∀ᵐ k ∂brillouin, |k| ≤ T/N^2 →
      (∫ z, averageRaw J C a e N s (k,z)^2 ∂κ k) ≤
        (reference.real univ)^2*(shearError n m (timeScale a) (timeMass a B) η T*N^4*Dk k^2) := by
  refine average_kernel (measurable_shearRaw J C a e N s)
    (A := fun k => shearError n m (timeScale a) (timeMass a B) η T*N^4*Dk k^2)
    (measurable_const.mul (Dk_continuous.measurable.pow_const 2)) ?_
  intro p hp
  have hu : 0 ≤ 9*(N*η)^2*(1+|p.2|)^2 := by positivity
  exact ⟨(temporal_scales a f hB hs hp hn hM).raw_integrable J hu
    (family_upper a f hp hn hM),mark_error a f hB hs hp hn hM j J T⟩

end Kpz.Profile.Gauge.Shear
