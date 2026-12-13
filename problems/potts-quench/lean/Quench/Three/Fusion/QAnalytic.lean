module

public import Quench.Three.Fusion.Q

/-!
# Regularity of the second normalization

The crossed scalar is analytic through the edges of the first
two strips. It remains nonzero until the points ±5/2, so the
upper and lower portions of those vertical edges are accessible.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Inversion

variable (β : Bulk ell) {t : ℂ}

theorem ratio_den (h : 0 ≤ t.re) (h' : t.re ≤ 5/2) : d (t+1/2) ≠ 0 :=
  d_nonzero (by simp; linarith) (by simp; linarith)

theorem ratio_ne (h : 0 ≤ t.re) (h' : t.re ≤ 5/2) : ratio t ≠ 0 :=
  div_ne_zero (d_nonzero (by simp; linarith) (by simp; linarith)) (ratio_den h h')

theorem normW_diff : Differentiable ℂ normW := by unfold normW; fun_prop

theorem ratio_analytic (h : 0 ≤ t.re) (h' : t.re ≤ 5/2) : AnalyticAt ℂ ratio t :=
  ((d_diff.comp (show Differentiable ℂ (fun z : ℂ => z+3/2) by fun_prop)).analyticAt t).div
    ((d_diff.comp (show Differentiable ℂ (fun z : ℂ => z+1/2) by fun_prop)).analyticAt t)
    (ratio_den h h')

theorem Q₀_analytic (h : t ∈ strip) : AnalyticAt ℂ (Q₀ β) t :=
  ((normW_diff.analyticAt t).pow 2).div (P_analytic β h) (P_ne β _)

theorem Qright_analytic (h : 0 ≤ t.re) (h' : t.re ≤ 5/2) : AnalyticAt ℂ (Qright β) t := by
  have hd := (ratio_analytic h h').pow 2
  refine analytic_cut (fun hl => Q₀_analytic β (by simpa [strip, abs_of_nonneg h] using hl))
    (fun hr => analytic_cut ?_ ?_ (fun _ => Q_outer β)) (fun _ => Q_join β)
  · intro hl
    have hp := P_analytic β (t := t-1) (by simp [strip, abs_le]; constructor <;> linarith)
    exact (hp.comp (f := fun z => z-1)
      ((show Differentiable ℂ (fun z : ℂ => z-1) by fun_prop).analyticAt t)).mul hd
  · intro hl
    have hp := P_analytic β (t := t-2) (by simp [strip, abs_le]; constructor <;> linarith)
    have hn : Differentiable ℂ (fun z : ℂ => (normW (z-3/2)-1)^2) :=
      ((normW_diff.comp (show Differentiable ℂ (fun z : ℂ => z-3/2) by fun_prop)).sub_const _).pow _
    exact ((hn.analyticAt t).div (hp.comp (f := fun z => z-2)
      ((show Differentiable ℂ (fun z : ℂ => z-2) by fun_prop).analyticAt t))
      (P_ne β _)).mul hd

theorem Q_diff_right (h : 0 < t.re) (h' : t.re ≤ 5/2) : DifferentiableAt ℂ (Q β) t := by
  refine (Qright_analytic β h.le h').differentiableAt.congr_of_eventuallyEq ?_
  filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds h)]
    with z hz using ite_eq_left (le_of_lt hz)

theorem Q_diff (h : |t.re| ≤ 5/2) : DifferentiableAt ℂ (Q β) t := by
  rcases lt_trichotomy t.re 0 with ht | ht | ht
  · refine (differentiable_mirror (Q_diff_right β (t := -star t)
      (by simpa using ht) (by simpa using (neg_le_abs _).trans h))).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun z => by simp only [Q_mirror, star_star]
  · have hc : |t.re| < 1/2 := by simp [ht]
    refine (Q₀_analytic β hc.le).differentiableAt.congr_of_eventuallyEq ?_
    filter_upwards [Complex.continuous_re.abs.continuousAt.eventually (gt_mem_nhds hc)]
      with z hz using Q_central β (le_of_lt hz)
  exact Q_diff_right β ht ((le_abs_self _).trans h)

theorem Q_ne_right (h : 0 ≤ t.re) (h' : t.re ≤ 5/2) (hn : t.re < 5/2 ∨ t.im ≠ 0) :
    Q β t ≠ 0 := by
  rcases le_total t.re (1/2) with e | e
  · have hc : t ∈ strip := by simpa [strip, abs_of_nonneg h] using e
    have hd : d (t-3/2) ≠ 0 ∧ d (t+3/2) ≠ 0 := by
      simpa using d_central (show (0:ℝ) < 3/2 by norm_num) (by norm_num)
        (t := t) (by rw [abs_of_nonneg h]; linarith)
    rw [Q_central β hc, normW_d]
    exact div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (mul_ne_zero hd.1 hd.2))) (P_ne β _)
  rcases le_total t.re (3/2) with g | g
  · rw [Q_middle_eq β e g]
    exact mul_ne_zero (P_ne β _) (pow_ne_zero _ (ratio_ne h h'))
  have hm : d (t-3/2-1) ≠ 0 := by
    rcases hn with hn | hn
    · apply d_nonzero_abs
      · simp
        linarith
      simp [abs_lt]
      constructor <;> linarith
    exact d_ne (by simpa using hn)
  have hp : d (t-3/2+1) ≠ 0 := d_nonzero (by simp; linarith) (by simp; linarith)
  rw [Q_outer_eq β g, normW_d_one]
  exact mul_ne_zero (div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (mul_ne_zero hm hp)))
    (P_ne β _)) (pow_ne_zero _ (ratio_ne h h'))

theorem Q_ne (h : |t.re| ≤ 5/2) (hn : |t.re| < 5/2 ∨ t.im ≠ 0) : Q β t ≠ 0 := by
  rcases le_total 0 t.re with e | e
  · rw [abs_of_nonneg e] at h hn
    exact Q_ne_right β e h hn
  rw [abs_of_nonpos e] at h hn
  have he := Q_ne_right β (t := -star t) (by simpa using e)
    (by simpa using h) (by simpa using hn)
  rw [Q_mirror] at he
  exact fun h => he (by rw [h, star_zero])

end Quench.Potts.Three.Spectral
end
