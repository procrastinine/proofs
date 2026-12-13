module

public import Mbl.Limits.LocalSpectrum

/-!
# The real correlation on a finite observation interval

A lower bound for the squared average forces a lower bound on the
integral of the absolute real correlation. Thus the real correlation
already detects slow relaxation, without any spectral assumptions.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace Dynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {D : Dynamics E} {x A v : E} {T f R : ℝ}

/-- The real part of the correlation, connected when x is centered. -/
def autocorrelation (D : Dynamics E) (x : E) (t : ℝ) : ℝ := (⟪x,D.U t x⟫_ℂ).re

lemma continuous_autocorrelation (D : Dynamics E) (x : E) :
    Continuous (D.autocorrelation x) :=
  Complex.continuous_re.comp (continuous_const.inner (𝕜 := ℂ) (D.continuous x))

lemma autocorrelation_neg (D : Dynamics E) (x : E) (s : ℝ) :
    D.autocorrelation x (-s) = D.autocorrelation x s := by
  unfold autocorrelation
  rw [← (D.U s).inner_map_map x (D.U (-s) x), ← D.add, add_neg_cancel, D.zero,
    ← inner_conj_symm, Complex.conj_re]

lemma autocorrelation_bound (D : Dynamics E) (x : E) (s : ℝ) :
    |D.autocorrelation x s| ≤ ‖x‖^2 := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [LinearIsometryEquiv.norm_map, sq]

variable [CompleteSpace E]

private lemma real_mean (D : Dynamics E) (x y : E) (T : ℝ) :
    (⟪y,D.mean 0 T x⟫_ℂ).re = T⁻¹ * ∫ t in 0..T, (⟪y,D.U t x⟫_ℂ).re := by
  rw [D.mean_inner, sub_zero, Complex.smul_re, smul_eq_mul,
    ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm
      ((continuous_const.inner (𝕜 := ℂ) (D.continuous x)).intervalIntegrable _ _)]
  rfl

lemma mean_against_orbit (D : Dynamics E) (x : E) (T s : ℝ) :
    (⟪D.mean 0 T x,D.U s x⟫_ℂ).re =
      T⁻¹ * ∫ t in -s..T-s, D.autocorrelation x t := by
  have hh (t : ℝ) : (⟪D.U s x,D.U t x⟫_ℂ).re = D.autocorrelation x (t-s) := by
    unfold autocorrelation
    rw [← (D.U s).inner_map_map x (D.U (t-s) x), ← D.add, add_sub_cancel]
  rw [← inner_conj_symm, Complex.conj_re, real_mean]
  simp_rw [hh]
  rw [intervalIntegral.integral_comp_sub_right, zero_sub]

/-- An exact time-domain identity for the squared norm of the mean. -/
theorem mean_square (D : Dynamics E) (x : E) (T : ℝ) :
    ‖D.mean 0 T x‖^2 =
      T⁻¹ * ∫ s in 0..T, T⁻¹ * ∫ t in -s..T-s, D.autocorrelation x t := by
  have hm := D.real_mean x (D.mean 0 T x) T
  rw [inner_self_eq_norm_sq_to_K] at hm
  have he : ((‖D.mean 0 T x‖ : ℂ)^2).re = ‖D.mean 0 T x‖^2 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  erw [he] at hm
  simp_rw [D.mean_against_orbit] at hm
  exact hm

/-- A finite-time lower bound on the integrated absolute real correlation. -/
theorem integrated_autocorrelation (D : Dynamics E) (x : E) (hT : 0 < T) :
    T * ‖D.mean 0 T x‖^2 ≤ 2 * ∫ t in 0..T, |D.autocorrelation x t| := by
  let C := ∫ t in -T..T, |D.autocorrelation x t|
  have hi := D.continuous_autocorrelation x
  have ha : C = 2 * ∫ t in 0..T, |D.autocorrelation x t| := by
    have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := T)
      (fun t => |D.autocorrelation x t|) 0
    simp_rw [zero_sub, neg_zero, D.autocorrelation_neg] at he
    unfold C
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi.abs.intervalIntegrable (-T) 0) (hi.abs.intervalIntegrable 0 T),
      ← he, two_mul]
  have hs (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
      (⟪D.mean 0 T x,D.U s x⟫_ℂ).re ≤ T⁻¹ * C := by
    rw [D.mean_against_orbit]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hst : -s ≤ T-s := by linarith
    exact (intervalIntegral.integral_mono hst (hi.intervalIntegrable _ _)
      (hi.abs.intervalIntegrable _ _) (fun t => le_abs_self _)).trans
      (intervalIntegral.integral_mono_interval (neg_le_neg hs.2) hst (sub_le_self T hs.1)
        (Eventually.of_forall fun _ => abs_nonneg _) (hi.abs.intervalIntegrable _ _))
  have hu := intervalIntegral.integral_mono_on (μ := volume) hT.le
    ((Complex.continuous_re.comp (continuous_const.inner (𝕜 := ℂ)
      (D.continuous x))).intervalIntegrable 0 T)
    intervalIntegrable_const hs
  have hm := D.real_mean x (D.mean 0 T x) T
  rw [inner_self_eq_norm_sq_to_K] at hm
  have he : ((‖D.mean 0 T x‖ : ℂ)^2).re = ‖D.mean 0 T x‖^2 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  erw [he] at hm
  rw [hm, mul_inv_cancel_left₀ hT.ne', ← ha]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_inv_cancel_left₀ hT.ne'] at hu
  exact hu

/-- It suffices to have trial observables whose guaranteed integrated
weight is unbounded along any sequence of observation times. -/
theorem not_integrable_of_slow
    (h : ∀ M : ℝ, ∃ (A v : E) (T f R : ℝ), HasDerivAt (fun t => D.U t A) v 0 ∧
      0 < T ∧ 0 < f ∧ 0 < R ∧ ‖A‖^2 ≤ R ∧ f ≤ ‖⟪A,x⟫_ℂ‖ ∧
      ‖v‖ * T * ‖x‖ ≤ f / 2 ∧ M < T * (f^2 / (4 * R))) :
    ¬ IntegrableOn (D.autocorrelation x) (Set.Ioi 0) := by
  intro hi
  obtain ⟨A,v,T,f,R,hv,hT,hf,hR,ha,ho,he,hM⟩ :=
    h (2 * ∫ t in Set.Ioi 0, |D.autocorrelation x t|)
  have hw := (mul_le_mul_of_nonneg_left (slow_mean hv hT hf hR ha ho he)
      hT.le).trans (D.integrated_autocorrelation x hT)
  rw [intervalIntegral.integral_of_le hT.le] at hw
  exact hM.not_ge (hw.trans (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hi.abs (Eventually.of_forall (fun _ => abs_nonneg _))
      (Eventually.of_forall fun _ hh => hh.1)) (by norm_num)))

end Dynamics

end Mbl.Limits
