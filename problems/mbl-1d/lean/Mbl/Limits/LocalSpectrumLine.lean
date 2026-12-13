module

public import Mbl.Limits.LocalSpectrumWindows

/-!
# Infinite-volume time bounds from scalar correlations

The Hilbert spaces and the probes can change with the volume. Pointwise
convergence of the real autocorrelation is sufficient, and there is no
need to take a limit of the trial observables.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace Dynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {D : Dynamics E} {x A v : E} {T f R : ℝ}

open Slow

variable {B η : ℝ}

/-- The same lower bound at every observation time, with no time
dependence in the positive coefficient B. -/
structure SlowTime (D : Dynamics E) (x : E) (η B : ℝ) : Prop where
  pos : 0 < B
  window : ∀ T : ℝ, 1 ≤ T → B / loss η T ≤ ‖D.mean 0 T x‖^2

lemma SlowTime.probe_pos (h : D.SlowTime x η B) : 0 < ‖x‖ := by
  have hm := (h.window 1 le_rfl).trans
    (pow_le_pow_left₀ (norm_nonneg _) (D.mean_bound zero_lt_one x) 2)
  by_contra! hz
  rw [le_antisymm hz (norm_nonneg _), zero_pow (by decide : 2 ≠ 0)] at hm
  exact (div_pos h.pos (loss_pos η le_rfl)).not_ge hm

theorem SlowTime.power (h : D.SlowTime x η B) (hη : 0 ≤ η) {α : ℝ} (hα : η < α) :
    ∃ b : ℝ, 0 < b ∧ ∀ T : ℝ, 1 ≤ T → b * T^(-α) ≤ ‖D.mean 0 T x‖^2 := by
  obtain ⟨K,hK,hh⟩ := Slow.power hη hα
  refine ⟨B / K,div_pos h.pos hK,fun T hT => ?_⟩
  refine le_trans ?_ ((div_le_div_of_nonneg_left h.pos.le (loss_pos η hT)
    (hh T hT)).trans (h.window T hT))
  rw [Real.rpow_neg (zero_le_one.trans hT), ← div_eq_mul_inv, div_div]

variable [CompleteSpace E]

theorem SlowTime.diverges (h : D.SlowTime x η B) (hη : 0 ≤ η) (he : η < 1) :
    Tendsto (fun T : ℝ => ∫ t in 0..T, |D.autocorrelation x t|) atTop atTop := by
  have ht := (Slow.diverges hη he h.pos).atTop_mul_const (by norm_num : (0 : ℝ) < 1/2)
  refine tendsto_atTop_mono' atTop ?_ ht
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have hp := zero_lt_one.trans_le hT
  have hw := (mul_le_mul_of_nonneg_left (h.window T hT) hp.le).trans
    (D.integrated_autocorrelation x hp)
  linarith

/-- The real part alone fails to be absolutely integrable on positive times. -/
theorem SlowTime.not_integrable (h : D.SlowTime x η B) (hη : 0 ≤ η) (he : η < 1) :
    ¬ IntegrableOn (D.autocorrelation x) (Set.Ioi 0) := by
  intro hi
  obtain ⟨T,hT,hu⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((h.diverges hη he).eventually (eventually_gt_atTop
      (∫ t in Set.Ioi 0, |D.autocorrelation x t|)))).exists
  rw [intervalIntegral.integral_of_le hT] at hu
  exact hu.not_ge (setIntegral_mono_set hi.abs (Eventually.of_forall fun _ => abs_nonneg _)
    (Eventually.of_forall fun _ hh => hh.1))

variable {H : ℕ → Type*} [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
    {F : ∀ i, Dynamics (H i)} {y : ∀ i, H i}

private lemma time_integral_limit {p : ℕ → ℝ → ℝ} {q : ℝ → ℝ}
    (hc : ∀ i, Continuous (p i)) (hb : ∀ i t, |p i t| ≤ 1)
    (ht : ∀ t, Tendsto (fun i => p i t) atTop (𝓝 (q t))) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun i => ∫ t in a..b, p i t) atTop (𝓝 (∫ t in a..b, q t)) := by
  simp only [intervalIntegral.integral_of_le hab]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun i => (hc i).aestronglyMeasurable) (integrable_const _) ?_
    (Eventually.of_forall ht)
  intro i
  exact Eventually.of_forall fun t => (Real.norm_eq_abs _).trans_le (hb i t)

/-- Strong convergence of the orbit in a common Hilbert space can be
replaced by convergence of one real-valued correlation. -/
theorem mean_square_limit (hb : ∀ i, ‖y i‖ ≤ 1)
    (h : ∀ t, Tendsto (fun i => (F i).autocorrelation (y i) t)
      atTop (𝓝 (D.autocorrelation x t))) (hT : 0 < T) :
    Tendsto (fun i => ‖(F i).mean 0 T (y i)‖^2) atTop (𝓝 (‖D.mean 0 T x‖^2)) := by
  simp_rw [mean_square]
  apply Tendsto.const_mul
  refine time_integral_limit ?_ ?_ ?_ hT.le
  · intro i
    simp_rw [← mean_against_orbit]
    exact Complex.continuous_re.comp
      (continuous_const.inner (𝕜 := ℂ) ((F i).continuous (y i)))
  · intro i s
    rw [← mean_against_orbit]
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [LinearIsometryEquiv.norm_map]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (((F i).mean_bound hT _).trans (hb i))).trans (hb i)
  · intro s
    apply Tendsto.const_mul
    refine time_integral_limit (fun i => (F i).continuous_autocorrelation (y i))
      (fun i t => ((F i).autocorrelation_bound (y i) t).trans ?_) h (by linarith)
    exact pow_le_one₀ (norm_nonneg _) (hb i)

theorem SlowTime.volume_limit (hb : ∀ i, ‖y i‖ ≤ 1)
    (h : ∀ t, Tendsto (fun i => (F i).autocorrelation (y i) t)
      atTop (𝓝 (D.autocorrelation x t))) (hs : ∀ i, (F i).SlowTime (y i) η B) :
    D.SlowTime x η B :=
  ⟨(hs 0).pos, fun T hT => ge_of_tendsto
    (mean_square_limit hb h (zero_lt_one.trans_le hT))
    (Eventually.of_forall fun i => (hs i).window T hT)⟩

variable {g C M c : ℝ} {N : ℕ}

theorem Trials.slow_time (h : D.Trials x g η C N f M) (hk : Calibration g η C N c) :
    D.SlowTime x η (c * f^(3+η) / M) :=
  ⟨h.coefficient hk, fun _ hT => h.time hk hT⟩

/-- Uniform trial estimates in the finite volumes suffice to rule out
integrable decay in the limit. The limit state needs no trial family. -/
theorem Trials.line (hg : 0 < g) (hη : 0 ≤ η) (he : η < 1) (hC : 0 < C)
    (hs : ∀ i, (F i).Trials (y i) g η C N f M)
    (h : ∀ t, Tendsto (fun i => (F i).autocorrelation (y i) t)
      atTop (𝓝 (D.autocorrelation x t))) :
    (∃ c : ℝ, 0 < c ∧ D.SlowTime x η (c * f^(3+η) / M)) ∧
      ¬ IntegrableOn (D.autocorrelation x) (Set.Ioi 0) := by
  obtain ⟨c,hk⟩ := calibrate hg hη hC N
  have hl := SlowTime.volume_limit (fun i => (hs i).probe) h
    (fun i => (hs i).slow_time hk)
  exact ⟨⟨c,hk.pos,hl⟩,hl.not_integrable hη he⟩

end Dynamics

end Mbl.Limits
