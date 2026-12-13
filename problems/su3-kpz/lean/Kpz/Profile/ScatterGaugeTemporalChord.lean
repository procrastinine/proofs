import Kpz.Profile.ScatterGaugeTemporalPhase

/-!
# Error relative to a deterministic momentum chord

Passing to complex exponentials permits arbitrary oscillation outside
the small momentum zone. Inside it, the mean-square linearized error
already has the required two factors of momentum.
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

lemma increment_bound (J : JointRows hS q Q κ) (C : Cutoff) (a : Fin (d-1))
    (he : 0 < ε) (hε : ε ≤ 1/128) (hs : |s| ≤ 1) (M : ℝ) (w : ℝ × Ω) :
    |increment J C a M ε s w| ≤ (∫ p in upper, |residual C d ε s p|)/ε^2 := by
  rw [increment,abs_div,abs_of_nonneg (sq_nonneg ε),←Real.norm_eq_abs]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (residual_phase_integrable J C a he hε hs _ w).norm
    (residual_plain he hε hs C d).abs fun p => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (J.phase_bound _ _)

lemma angular_bounded (J : JointRows hS q Q κ) (C : Cutoff) (a : Fin (d-1))
    (f : Family e η) (hs : |s| ≤ 1) (N : ℝ) :
    ∃ A : ℝ, ∀ w, |angular J C a e N s w| ≤ A := by
  refine ⟨(∑ i, (∫ p in upper, |residual C d (e i) s p|)/e i^2)/m,?_⟩
  intro w
  rw [angular,abs_div,abs_of_pos f.count_pos]
  exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => increment_bound J C a (f.pos i)
    ((f.small i).trans f.limit) hs _ _)) (by positivity)

lemma linear_error (f : ℝ × Ω → ℝ) (hf : Measurable f)
    (hu : ∃ A : ℝ, ∀ w, |f w| ≤ A)
    (κ : Kernel ℝ Ω) [IsMarkovKernel κ] (k N b : ℝ) :
    fibreError κ (signalPhase f) (signalPhase (chordShift N b)) k ≤
      ∫ z, (-f (k,z) + chordShift N b (k,z))^2 ∂κ k := by
  obtain ⟨A,hA⟩ := hu
  have hi : Integrable (fun z => (-f (k,z) + chordShift N b (k,z))^2) (κ k) := by
    have hh : Measurable (fun z => -f (k,z) + chordShift N b (k,z)) :=
      ((hf.comp (measurable_const.prodMk measurable_id)).neg.add
      ((chord_measurable N b).comp (measurable_const.prodMk measurable_id)))
    apply Integrable.of_bound (hh.pow_const 2).aestronglyMeasurable
      ((A+|b*N^2*(Abel.phase k).im|)^2)
    refine .of_forall fun z => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _),←sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _) _ _
    exact (abs_add_le _ _).trans (add_le_add ((abs_neg _).trans_le (hA _)) le_rfl)
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hi (.of_forall fun z => ?_)
  change ‖signalPhase f (k,z) - signalPhase (chordShift N b) (k,z)‖^2 ≤
    (-f (k,z)+chordShift N b (k,z))^2
  rw [signalPhase,signalPhase,unit_abel,unit_abel,←sq_abs (-f (k,z)+_)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((Abel.phase_lipschitz _ _).trans_eq (by rw [sub_neg_eq_add])) _

theorem chord_error (a : Fin (d-1)) (f : Family e η) (hB : Envelope C d B)
    (hs : |s| ≤ 1) (hn : 0 < N)
    (hM : ∀ i, 8 ≤ N*e i ∧ (d:ℝ) ≤ N*e i) (j : Fin n)
    (J : JointRows hS (S.V.T j) (normalizedProbe (S.V.T j)) κ) (ht : 0 < T) :
    PhaseEstimate κ N (angular J C a e N s)
      (chordShift N (coefficient C a e N s))
      (2*(reference.real univ^2*shearError n m (timeScale a) (timeMass a B) η T)*T+16/T) := by
  have hf := angular_measurable J C a e N s
  have hg := chord_measurable (Ω := Ω) N (coefficient C a e N s)
  have ha := shearError_nonneg (m := m) (n := n) (H := timeMass a B) (η := η) (T := T)
    (scale_pos a).le
  refine (fun h : _ ∧ _ => ⟨hf,hg,h.1,h.2⟩) (cutError (signal_unimodular hf) (signal_unimodular hg) ht hn
    (mul_nonneg (sq_nonneg _) ha) ?_)
  filter_upwards [average_error a f hB hs hn hM j J T] with k hk hk'
  have hb := hk hk'
  simp_rw [angular_linearization J C a f hs hn _ hM] at hb
  exact (linear_error _ hf (angular_bounded J C a f hs N) κ k N _).trans
    (hb.trans_eq (by ring))

end Kpz.Profile.Gauge.Shear
