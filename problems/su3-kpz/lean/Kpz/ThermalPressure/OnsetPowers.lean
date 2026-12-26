import Kpz.ThermalPressure.DelayLaw

/-!
# Temperature powers in the delay estimate

Only one-sided estimates are needed from equilibrium. An upper bound
for the susceptibility and a lower bound for its integral suffice.
Here those estimates are hypotheses, separately for each sign.
-/

noncomputable section

open MeasureTheory Filter Set Kpz.LaxFamily Kpz.Profile Kpz.Profile.Scatter Kpz.ThermalTransport
open Kpz.ThermalHierarchy Kpz.Yangian Kpz.ThermalDefect.Slots.Rectangular
open Kpz.ThermalTransport.SumRule Matrix
open scoped Topology

namespace Kpz.ThermalPressure.Kernel.Onset

variable {n d p m : ℕ} [NeZero d] [NeZero p] [NeZero m] {S : Kpz.LaxFamily.Setting n d}
    (hS : IsDefiningSU S) {site : RowIndex d}
    (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1))
    (hc : Periodic.width (axis 0) + 1 ≤ m) {v : Fin n → ℝ} (hv : v ≠ 0)
    {q : Matrix (Fin d) (Fin d) ℂ} {Γ : ℝ → ℝ}

include hv in
lemma exact_scale (hΓ : 0 < Γ 0) {b : ℝ} (hb : b ≠ 0) :
    timescale hS D v Γ b =
      |b| * |timeSpeed hS D b|^2 /
        (factor hS D v Γ * (|b| * spaceFactor hS D b))^(3/2:ℝ) := by
  have ht := time_pos hS D hv hΓ hb
  have hs := spaceFactor_pos hS D b
  have hp := abs_pos.mpr hb
  have hf := factor_pos hS D hv hΓ
  have hk : 0 < |timeSpeed hS D b| := by rw [mean_speed]; exact mul_pos hp (timeMean_pos _ _ _)
  have he := time_ratio hS D hv hΓ hb
  rw [← mul_div_assoc,← mul_div_assoc,Real.div_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hk.le,show (4/3:ℝ)*(3/2)=2 by norm_num,Real.rpow_two,
    div_eq_div_iff ht.ne' (by positivity)] at he
  rw [eq_div_iff (by positivity),he,mul_comm]

def prefactor (v : Fin n → ℝ) (Γ : ℝ → ℝ) (c C : ℝ) :=
  c^2 / (factor hS D v Γ * C)^(3/2:ℝ)

include hv in
lemma prefactor_pos (hΓ : 0 < Γ 0) {c C : ℝ} (hp : 0 < c) (hP : 0 < C) :
    0 < prefactor hS D v Γ c C :=
  div_pos (sq_pos_of_pos hp) (Real.rpow_pos_of_pos (mul_pos (factor_pos hS D hv hΓ) hP) _)

include hv in
lemma positive_estimate (hΓ : 0 < Γ 0) {b c C : ℝ} (hb : 1 < b) (hp : 0 < c)
    (hl : c*Real.log b ≤ timeSpeed hS D b) (hu : b * spaceFactor hS D b ≤ C) :
    prefactor hS D v Γ c C * (b * Real.log b^2) ≤ timescale hS D v Γ b := by
  have hp' := factor_pos hS D hv hΓ
  have hs := spaceFactor_pos hS D b
  have hb' := one_pos.trans hb
  rw [exact_scale hS D hv hΓ hb'.ne',abs_of_pos hb',abs_of_pos (speed_pos hS D hb')]
  calc
    _ = b * (c * Real.log b)^2 / (factor hS D v Γ * C)^(3/2:ℝ) := by unfold prefactor; ring
    _ ≤ _ := by
      refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
      · have := Real.log_pos hb
        gcongr
      exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hu hp'.le) (by norm_num)

include hv in
lemma negative_estimate (hΓ : 0 < Γ 0) {b c C : ℝ} (hb : 0 < b) (hp : 0 < c) (hP : 0 < C)
    (hl : c*b^2 ≤ -timeSpeed hS D (-b)) (hu : spaceFactor hS D (-b) ≤ C*b) :
    prefactor hS D v Γ c C * b^2 ≤ timescale hS D v Γ (-b) := by
  have hp' := factor_pos hS D hv hΓ
  have hs := spaceFactor_pos hS D (-b)
  rw [exact_scale hS D hv hΓ (neg_ne_zero.mpr hb.ne'),abs_neg,abs_of_pos hb]
  have he : (b^2)^(3/2:ℝ) = b^3 := by
    rw [← Real.rpow_natCast_mul hb.le,show (↑(2:ℕ):ℝ)*(3/2) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]
  calc
    _ = b * (c*b^2)^2 / (factor hS D v Γ * (b * (C*b)))^(3/2:ℝ) := by
      rw [show factor hS D v Γ * (b * (C*b)) = factor hS D v Γ * C * b^2 by ring,
        Real.mul_rpow (by positivity) (by positivity),he,prefactor]
      field_simp
    _ ≤ _ := by
      refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
      · have := hl.trans (neg_le_abs _)
        gcongr
      gcongr

variable [NeZero (d-1)] (hd : 2 ≤ d) (hΓ : StrongLimit q Γ) (hq : qᴴ = q)
  (hq₀ : q ≠ 0) (hqt : trace q = 0)
include hd hΓ hq hq₀ hqt

theorem log_delay {c C : ℝ} (hp : 0 < c) (hP : 0 < C)
    (hl : ∀ᶠ b in atTop, c*Real.log b ≤ timeSpeed hS D b)
    (hu : ∀ᶠ b in atTop, b * spaceFactor hS D b ≤ C) :
    Law hS D hc hv Γ id (fun b => b * Real.log b^2) := by
  have hz := hΓ.zero_pos hd hq hq₀ hqt
  refine of_estimate hS D hc hv hd hΓ hq hq₀ hqt ?_ ?_ ?_
    (prefactor_pos hS D hv hz hp hP) ?_
  · filter_upwards [eventually_gt_atTop 0] with b hb
    exact abs_of_pos hb
  · filter_upwards [eventually_gt_atTop 1] with b hb
    exact mul_pos (one_pos.trans hb) (sq_pos_of_pos (Real.log_pos hb))
  · have hh := (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).pow 2
    rw [show (0:ℝ)^2 = 0 by norm_num] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with b hb
    have := Real.log_pos hb
    simp only [Function.comp_apply]
    field_simp
  filter_upwards [hl,hu,eventually_gt_atTop 1] with b h₁ h₂ hb
  exact positive_estimate hS D hv hz hb hp h₁ h₂

theorem square_delay {c C : ℝ} (hp : 0 < c) (hP : 0 < C)
    (hl : ∀ᶠ b : ℝ in atTop, c*b^2 ≤ -timeSpeed hS D (-b))
    (hu : ∀ᶠ b : ℝ in atTop, spaceFactor hS D (-b) ≤ C*b) :
    Law hS D hc hv Γ Neg.neg (fun b => b^2) := by
  have hz := hΓ.zero_pos hd hq hq₀ hqt
  refine of_estimate hS D hc hv hd hΓ hq hq₀ hqt ?_ ?_ ?_
    (prefactor_pos hS D hv hz hp hP) ?_
  · filter_upwards [eventually_gt_atTop 0] with b hb
    exact (abs_neg b).trans (abs_of_pos hb)
  · filter_upwards [eventually_gt_atTop 0] with b hb
    exact sq_pos_of_pos hb
  · refine tendsto_inv_atTop_zero.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with b hb
    field_simp
  filter_upwards [hl,hu,eventually_gt_atTop 0] with b h₁ h₂ hb
  exact negative_estimate hS D hv hz hb hp hP h₁ h₂

end Kpz.ThermalPressure.Kernel.Onset
