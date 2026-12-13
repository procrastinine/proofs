import Kpz.Profile.WaveContactPole
import Kpz.Profile.WaveContactShift

/-!
# The transported charge at the strip edge

The width logarithm comes from the bulk of the charge spectrum,
where the inverse is insensitive to the distance to the edge. The
remaining term can grow with the reciprocal distance but has no
width logarithm.
-/

noncomputable section

open Matrix Kpz.CurrentBound
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter.RectangleModule

open Braid Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {d a s : ℕ} [NeZero d] {t : ℝ} {q : Mat (Fin d)}
  (R : RectangleModule ι d a s) (ha₀ : 1 ≤ a) (ha : a < d)

theorem shiftCharge_split_sq (hd : 2 ≤ d) (hs : d ≤ s) (htr : trace q = 0)
    (hq : trace (qᴴ*q) = d) (ht : |t| < 1) :
    normalizedHS (R.shiftCharge ha₀ ha q t)^2 ≤
      3136*d*|t|^2*(log (2*(s:ℝ)) + 1/(1-|t|)^2) := by
  obtain ⟨Y,he,hc⟩ := R.shiftCharge_resolvent ha₀ ha hd htr hq ht
  obtain ⟨M,hM,_⟩ := resolvent_exists (R.total_hermitian ha.le) (R.total_gap ha₀ ha) ht
  have hy : Y = -(t:ℂ) • (M*R.relativeSpin) := by
    rw [← Matrix.mul_smul,← he,← Matrix.mul_assoc,hM,Matrix.one_mul]
  rw [hy,hs_smul,norm_neg,Complex.norm_real,Real.norm_eq_abs] at hc
  have hs₁ : 1 ≤ s := by omega
  have hu : (1:ℝ) ≤ s := by exact_mod_cast hs₁
  have hs' : (0:ℝ) < s := by linarith
  have ht' := sub_pos.mpr ht
  have hl : 0 ≤ log (2*(s:ℝ)) := log_nonneg (by linarith)
  have hp := Ward.total_split R ha₀ ha hs₁ ht hM
  refine hc.trans ?_
  calc
    _ ≤ 2 * (|t| *(normalizedHS M*‖R.relativeSpin‖))^2 := by
      have hn := normalizedHS_nonneg (M*R.relativeSpin)
      gcongr
      exact hs_mul_right _ _
    _ ≤ 2 * (|t|^2*(392*d*(log (2*(s:ℝ)) + 1/(1-|t|)^2)/(s:ℝ)^2 * (2*(s:ℝ))^2)) := by
      rw [mul_pow,mul_pow]
      have hr := R.relativeSpin_le ha hs
      gcongr
    _ = _ := by field_simp; ring

theorem shiftCharge_split (hd : 2 ≤ d) (hs : d ≤ s) (htr : trace q = 0)
    (hq : trace (qᴴ*q) = d) (ht : |t| < 1) :
    normalizedHS (R.shiftCharge ha₀ ha q t) ≤
      56 * Real.sqrt d * |t| * (Real.sqrt (Real.log (2*(s:ℝ))) + 1/(1-|t|)) := by
  have hs' : (2:ℝ) ≤ s := by exact_mod_cast hd.trans hs
  have hl : 0 ≤ log (2*(s:ℝ)) := log_nonneg (by linarith)
  have ht' := sub_pos.mpr ht
  refine le_of_sq_le_sq ((R.shiftCharge_split_sq ha₀ ha hd hs htr hq ht).trans ?_) (by positivity)
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),add_sq,
    Real.sq_sqrt hl,div_pow,one_pow]
  have hn : 0 ≤ (d:ℝ)*|t|^2*Real.sqrt (log (2*(s:ℝ)))*(1/(1-|t|)) := by positivity
  nlinarith

end Kpz.Profile.Scatter.RectangleModule
