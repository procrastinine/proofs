module

public import Mbl.LateTime.Phase

/-!
# Time windows and averaging over offsets

A short additional average smooths the endpoints of a time window.
For bounded functions this changes the integral by at most the
length of the discarded and added pieces. For nonnegative functions
one may enlarge the window to get a one-sided estimate instead.
-/

@[expose] public section
noncomputable section

open MeasureTheory Finset

namespace Mbl.LateTime

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F G : ℝ → V} {T r : ℝ}

lemma mean_sub (hf : Continuous F) (hg : Continuous G) (T : ℝ) :
    mean (fun t => F t - G t) T = mean F T - mean G T := by
  rw [mean, mean, mean, intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _), smul_sub]

lemma mean_finsetSum {α : Type*} {f : α → ℝ → V} (s : Finset α)
    (h : ∀ i, Continuous (f i)) (T : ℝ) :
    mean (fun t => ∑ i ∈ s, f i t) T = ∑ i ∈ s, mean (f i) T := by
  simp only [mean, intervalIntegral.integral_finsetSum (fun i _ =>
    (h i).intervalIntegrable _ _), Finset.smul_sum]

lemma mean_interval_bound (hT : 0 < T) {C : ℝ} (h : ∀ t ∈ Set.Icc 0 T, ‖F t‖ ≤ C) :
    ‖mean F T‖ ≤ C := by
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
    (f := F) (C := C) fun t ht => h t (by
      rw [Set.uIoc_of_le hT.le] at ht
      exact Set.Ioc_subset_Icc_self ht)
  rw [sub_zero, abs_of_pos hT] at hh
  rw [mean,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hT,inv_mul_le_iff₀ hT,mul_comm]
  exact hh

lemma mean_const [CompleteSpace V] (hT : 0 < T) (v : V) :
    mean (fun _ => v) T = v := by
  simp [mean, smul_smul, hT.ne']

lemma mean_map {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace V] [CompleteSpace W] (hf : Continuous F) (L : V →L[ℝ] W) (T : ℝ) :
    mean (fun t => L (F t)) T = L (mean F T) := by
  rw [mean, mean, map_smul, L.intervalIntegral_comp_comm (hf.intervalIntegrable _ _)]

def timeWindow (F : ℝ → V) (T s : ℝ) := ∫ t in (0:ℝ)..T, F (s+t)

def smoothed (F : ℝ → V) (T a r : ℝ) := mean (fun s => timeWindow F T (a+s)) r

lemma timeWindow_eq (F : ℝ → V) (T s : ℝ) :
    timeWindow F T s = ∫ t in s..s+T, F t := by
  rw [timeWindow, intervalIntegral.integral_comp_add_left, add_zero]

lemma timeWindow_continuous (hf : Continuous F) (T : ℝ) : Continuous (timeWindow F T) := by
  have hc : Continuous (fun b : ℝ => ∫ t in (0:ℝ)..b, F t) :=
    intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable _ _) _
  have he (s : ℝ) :
      timeWindow F T s = (∫ t in (0:ℝ)..s+T, F t) - ∫ t in (0:ℝ)..s, F t := by
    rw [timeWindow_eq, ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 s) (hf.intervalIntegrable s (s+T)), add_sub_cancel_left]
  rw [show timeWindow F T = _ from funext he]
  exact (hc.comp (continuous_id.add continuous_const)).sub hc

lemma window_change (hf : Continuous F) (hb : ∀ t, ‖F t‖ ≤ 1) (T : ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    ‖timeWindow F T s - ∫ t in (0:ℝ)..T, F t‖ ≤ 2*s := by
  have he : timeWindow F T s - (∫ t in (0:ℝ)..T, F t) =
      (∫ t in T..T+s, F t) - ∫ t in (0:ℝ)..s, F t := by
    rw [timeWindow_eq, add_comm s T]
    have hu := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.intervalIntegrable 0 s) (hf.intervalIntegrable s (T+s))
    have hv := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.intervalIntegrable 0 T) (hf.intervalIntegrable T (T+s))
    rw [← hv] at hu
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm, hu, add_comm])
  rw [he, two_mul]
  apply (norm_sub_le _ _).trans
  have hh (a b : ℝ) : ‖∫ t in a..b, F t‖ ≤ 1 * |b-a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => hb t)
  simpa only [one_mul, add_sub_cancel_left, sub_zero, abs_of_nonneg hs] using
    add_le_add (hh T (T+s)) (hh 0 s)

theorem smoothing_error [CompleteSpace V] (hf : Continuous F) (hb : ∀ t, ‖F t‖ ≤ 1)
    (T : ℝ) (hr : 0 < r) :
    ‖(∫ t in (0:ℝ)..T, F t) - smoothed F T 0 r‖ ≤ 2*r := by
  rw [norm_sub_rev, smoothed, ← mean_const hr (∫ t in (0:ℝ)..T, F t),
    ← mean_sub (F := fun s => timeWindow F T (0+s))
      ((timeWindow_continuous hf _).comp (continuous_const.add continuous_id)) continuous_const]
  apply mean_interval_bound hr
  intro s hs
  simpa only [zero_add] using!
    (window_change hf hb T hs.1).trans (mul_le_mul_of_nonneg_left hs.2 (by norm_num : (0:ℝ) ≤ 2))

private lemma integral_real {F : ℝ → ℂ} (hf : Continuous F) (a b : ℝ) :
    (∫ t in a..b, F t).re = ∫ t in a..b, (F t).re :=
  (Complex.reCLM.intervalIntegral_comp_comm (hf.intervalIntegrable a b)).symm

theorem smoothing_upper {F : ℝ → ℂ} (hf : Continuous F) (hn : ∀ t, 0 ≤ (F t).re)
    (hT : 0 < T) (hr : 0 < r) :
    (∫ t in (0:ℝ)..T, F t).re ≤ (smoothed F (T+r) (-r) r).re := by
  let K := fun s => timeWindow F (T+r) (-r+s)
  have hc : Continuous K := (timeWindow_continuous hf _).comp (continuous_const.add continuous_id)
  change _ ≤ Complex.reCLM (mean K r)
  rw [← mean_map hc, mean, smul_eq_mul, le_inv_mul_iff₀ hr]
  have hle (s : ℝ) (hs : s ∈ Set.Icc 0 r) :
      (∫ t in (0:ℝ)..T, F t).re ≤ (K s).re := by
    rw [integral_real hf, show K s = _ from timeWindow_eq F (T+r) (-r+s), integral_real hf]
    exact intervalIntegral.integral_mono_interval (by linarith [hs.2]) hT.le
      (by linarith [hs.1]) (ae_of_all _ hn)
      ((Complex.continuous_re.comp hf).intervalIntegrable _ _)
  have hh := intervalIntegral.integral_mono_on (μ := volume) hr.le
    (intervalIntegrable_const (c := (∫ t in (0:ℝ)..T, F t).re))
    ((Complex.continuous_re.comp hc).intervalIntegrable _ _) hle
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using! hh

lemma smoothed_finsetSum {α : Type*} {f : α → ℝ → V} (s : Finset α)
    (h : ∀ i, Continuous (f i)) (T a r : ℝ) :
    smoothed (fun t => ∑ i ∈ s, f i t) T a r = ∑ i ∈ s, smoothed (f i) T a r := by
  have he (u : ℝ) : timeWindow (fun t => ∑ i ∈ s, f i t) T (a+u) =
      ∑ i ∈ s, timeWindow (f i) T (a+u) := by
    simp_rw [timeWindow_eq]
    exact intervalIntegral.integral_finsetSum fun i _ => (h i).intervalIntegrable _ _
  simp_rw [smoothed, he]
  exact mean_finsetSum s (f := fun i u => timeWindow (f i) T (a+u))
    (fun i => (timeWindow_continuous (h i) T).comp (continuous_const.add continuous_id)) r

end Mbl.LateTime
