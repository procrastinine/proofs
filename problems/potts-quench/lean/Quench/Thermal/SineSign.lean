module

public import Quench.Thermal.EdgeWave

/-!
# Sign of a sine transform on a half-line

For a decreasing integrable density the positive half of each
period outweighs the negative half. This prevents cancellation
of the late oscillation of a nonzero thermal momentum mode.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Real
namespace Quench.Thermal

variable {x u v r t T κ b y : ℝ}


theorem sine_nonnegative {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0))
    (hm : AntitoneOn g (Ioi 0)) (hk : 0 < κ) :
    0 ≤ ∫ y in Ioi (0:ℝ), g y * sin (κ*y) := by
  let P := π/κ
  have hp : 0 < P := by unfold P; positivity
  have he : κ*P = π := mul_div_cancel₀ _ hk.ne'
  let L (n : ℕ) := (n:ℝ)*(2*P)
  let F (y : ℝ) := g y * sin (κ*y)
  have hi : IntegrableOn F (Ioi 0) :=
    hg.mul_bdd (by fun_prop) (ae_of_all _ fun _ => abs_sin_le_one _)
  have ht : Tendsto L atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have hh (n : ℕ) : 0 ≤ ∫ y in (0:ℝ)..L n, F y := by
    induction n with
    | zero => simp [L]
    | succ n ih =>
      have hn : 0 ≤ L n := by unfold L; positivity
      have h₁ : IntervalIntegrable F volume 0 (L n) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hn).mpr
          (hi.mono_set fun _ hy => hy.1)
      have h₂ : IntervalIntegrable F volume (L n) (L n+P) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mpr
          (hi.mono_set fun _ hy => hn.trans_lt hy.1)
      have h₃ : IntervalIntegrable F volume (L n+P) (L n+P+P) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mpr
          (hi.mono_set fun _ hy => (show 0 ≤ L n+P by positivity).trans_lt hy.1)
      have h₄ : IntervalIntegrable (fun y => F (y+P)) volume (L n) (L n+P) := by
        simpa only [add_sub_cancel_right] using h₃.comp_add_right P
      rw [show L (n+1) = L n+P+P by unfold L;push_cast;ring,
        ← intervalIntegral.integral_add_adjacent_intervals h₁ (h₂.trans h₃),
        ← intervalIntegral.integral_add_adjacent_intervals h₂ h₃,
        ← intervalIntegral.integral_comp_add_right (a := L n) (b := L n+P) F P,
        ← intervalIntegral.integral_add h₂ h₄]
      refine add_nonneg ih (intervalIntegral.integral_nonneg (by linarith) ?_)
      intro y hy
      have hy₀ := hn.trans hy.1
      rcases hy₀.eq_or_lt with h|h
      · subst y
        simp [F,he]
      have hs : 0 ≤ sin (κ*y) := by
        have heq : κ*y = κ*(y-L n) + (n:ℝ)*(2*π) := by
          unfold L
          rw [← he]
          ring
        rw [heq,sin_add_nat_mul_two_pi]
        exact sin_nonneg_of_nonneg_of_le_pi
          (mul_nonneg hk.le (sub_nonneg.mpr hy.1))
          ((mul_le_mul_of_nonneg_left (by linarith [hy.2] : y-L n ≤ P) hk.le).trans_eq he)
      dsimp only [F]
      rw [mul_add κ y P,he,sin_add_pi,mul_neg,← sub_eq_add_neg,← sub_mul]
      exact mul_nonneg (sub_nonneg.mpr (hm h (add_pos h hp) (le_add_of_nonneg_right hp.le))) hs
  exact ge_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 hi ht) (.of_forall hh)

theorem edgeSin_sign (hx : 0 < x) (hx' : x < 1) (κ : ℝ) : 0 ≤ κ*edgeSin x κ := by
  have h (k : ℝ) (hk : 0 < k) : 0 ≤ edgeSin x k :=
    sine_nonnegative (edge_integrable hx hx') (fun _ ha _ _ hab => edge_antitone hx ha hab) hk
  rcases lt_trichotomy κ 0 with hk|rfl|hk
  · have h₁ := h (-κ) (neg_pos.mpr hk)
    have he : edgeSin x (-κ) = -edgeSin x κ := by
      simp [edgeSin,neg_mul,sin_neg,mul_neg,integral_neg]
    rw [he,neg_nonneg] at h₁
    exact mul_nonneg_of_nonpos_of_nonpos hk.le h₁
  · simp
  exact mul_nonneg hk.le (h κ hk)

end Quench.Thermal
end
