import Kpz.ThermalPressure.WindowUpper
import Kpz.ThermalCells.DiffusiveLower

/-!
# Diffusion where the time factor vanishes

At a nonzero inverse temperature where the time factor of a flow vanishes, the
spatial moments of the spin of a rectangular site are those of a diffusion, up to powers of
the logarithm of the time. The upper bound comes from the variance of the integrated
current, and the lower bound from the overlap with the next charge.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalHierarchy Kpz.Profile Kpz.Singlet Filter MeasureTheory
open Kpz.ThermalPressure.Pulse Kpz.Transport
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.ThermalDefect Kpz.ThermalDefect.Slots
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter Kpz.Profile.Scatter.RectangleModule
open Kpz.Profile.Scatter.Cell
open scoped Topology InnerProductSpace

namespace Kpz.ThermalPressure.Kernel

variable {n d p m : ℕ} [NeZero d] [NeZero p] [NeZero m] {S : Kpz.LaxFamily.Setting n d}
  (hS : IsDefiningSU S) {site : RowIndex d}
  (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)) {c : Flows}

/-- At a zero of the time factor the variance for the cells is diffusive at every momentum. -/
lemma cell_diffusive (hc : Periodic.width c + 1 ≤ m) {β : ℝ} {v : Fin n → ℝ}
    (hv : v ≠ 0) (h₀ : flowTime hS D c β = 0) : ∃ K : ℝ, 0 < K ∧ ∀ k u : ℝ, 0 ≤ u →
      (cellCharges hS D hc β hv).spectrum.variance k u ≤ K*((1+u)*(1+Real.log (1+u))^14) := by
  obtain ⟨K,hK,h⟩ := cell_variance hS D hc hv
  refine ⟨K*(256*3^14),by positivity,fun k u hu => ?_⟩
  obtain ⟨M,hM⟩ : ∃ M, M = 4*Real.sqrt (Real.sqrt (1+u)) := ⟨_,rfl⟩
  have h₁ : 1 ≤ Real.sqrt (Real.sqrt (1+u)) :=
    Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by linarith))
  have hM₁ : 4 ≤ M := by rw [hM]; linarith
  have hM₂ : M^4 = 256*(1+u) := by
    rw [hM,mul_pow,show (Real.sqrt (Real.sqrt (1+u)))^4 = ((Real.sqrt (Real.sqrt (1+u)))^2)^2 by ring,
      Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (by linarith)]
    norm_num
  have h₂ := h k M u hM₁ hu (by rw [hM₂]; linarith) (by rw [h₀,abs_zero,zero_mul]; positivity)
  refine h₂.trans ?_
  have hl₀ : 0 ≤ Real.log (1+u) := Real.log_nonneg (by linarith)
  have hl : 1+Real.log M ≤ 3*(1+Real.log (1+u)) := by
    have h₃ : 4*Real.log M = Real.log 256 + Real.log (1+u) := by
      rw [← Real.log_mul (by norm_num) (by linarith),← hM₂,Real.log_pow]; norm_num
    have h₄ : Real.log 256 = 8*Real.log 2 := by
      rw [show (256:ℝ) = 2^8 by norm_num,Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have hl₂ : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  calc K*(M^4*(1+Real.log M)^14) ≤ K*(256*(1+u)*(3*(1+Real.log (1+u)))^14) := by
        rw [hM₂]; gcongr
    _ = _ := by ring

/-- **The lower bound at a zero of the time factor.** -/
theorem flow_moment_lower (hc : Periodic.width c + 1 ≤ m) {β : ℝ} {v : Fin n → ℝ}
    (hv : v ≠ 0) (hne : c ≠ 0) (h₀ : flowTime hS D c β = 0) {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ ≤ 2) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ t : ℝ in atTop, b*(t^(ℓ/2)/(Real.log t)^36) ≤
      (siteCharges hS D hc β hv).correlation.moment ℓ t := by
  rcases hℓ'.eq_or_lt with rfl | hℓ₂
  · obtain ⟨b,hb,h⟩ := (chain hS D).physical_lower
      hc v β (site_act hS D hv) (RationalSquare.statics _ v (site_act hS D hv))
      (RationalSquare.moment_regular _ v) hne
    refine ⟨b,hb,?_⟩
    filter_upwards [h,eventually_ge_atTop 3] with t ht ht₃
    refine le_trans ?_ ht
    have hl : 1 ≤ Real.log t := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    rw [div_self two_ne_zero,Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (div_le_self (by linarith) (one_le_pow₀ hl)) hb.le
  obtain ⟨K,hK,hvar⟩ := cell_diffusive hS D hc hv h₀
  exact (chain hS D).moment_lower hc v β (site_act hS D hv) hne hK.le hvar hℓ hℓ₂

/-- **The diffusive law at a zero of the time factor.** For a nonzero flow at an inverse
temperature `β` where the time factor vanishes, every spatial moment of an order `ℓ ≤ 2` is
`t^{ℓ/2}` up to powers of the logarithm, and the second moment grows at least linearly. -/
theorem flow_diffusive (hc : Periodic.width c + 1 ≤ m) {β : ℝ} {v : Fin n → ℝ}
    (hv : v ≠ 0) (hne : c ≠ 0) (h₀ : flowTime hS D c β = 0) :
    (∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 2 → ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      b*(t^(ℓ/2)/(Real.log t)^36) ≤ (siteCharges hS D hc β hv).correlation.moment ℓ t ∧
      (siteCharges hS D hc β hv).correlation.moment ℓ t ≤ C*(t^(ℓ/2)*(Real.log t)^16)) ∧
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ t : ℝ in atTop,
      b*t ≤ (siteCharges hS D hc β hv).correlation.moment 2 t := by
  refine ⟨fun ℓ hℓ hℓ' => ?_,(chain hS D).physical_lower
      hc v β (site_act hS D hv) (RationalSquare.statics _ v (site_act hS D hv))
      (RationalSquare.moment_regular _ v) hne⟩
  obtain ⟨b,hb,h₁⟩ := flow_moment_lower hS D hc hv hne h₀ hℓ hℓ'
  obtain ⟨C,hC,h₂⟩ := flow_moment_upper hS D hc β hv hℓ hℓ'
  refine ⟨b,C*2^16,hb,by positivity,?_⟩
  filter_upwards [h₁,eventually_ge_atTop 3] with t ht ht₃
  refine ⟨ht,(h₂ t (by linarith)).trans ?_⟩
  have ht₀ : 0 < t := by linarith
  have hl : 1 ≤ Real.log t := by
    rw [Real.le_log_iff_exp_le ht₀]
    linarith [Real.exp_one_lt_d9]
  have hl₂ : Real.log (2+t) ≤ 2*Real.log t := by
    have h₃ := Real.log_le_log (by linarith) (by nlinarith : 2+t ≤ t^2)
    rw [Real.log_pow] at h₃
    exact_mod_cast h₃
  have hl₃ : 0 ≤ Real.log (2+t) := Real.log_nonneg (by linarith)
  rw [h₀,abs_zero,zero_mul,Real.zero_rpow (by norm_num),add_zero,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  rw [Real.mul_rpow (Real.sqrt_nonneg _) (by positivity)]
  have h₃ : Real.sqrt t^ℓ = t^(ℓ/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul ht₀.le]; congr 1; ring
  have h₄ : (Real.log (2+t)^8)^ℓ ≤ 2^16*(Real.log t)^16 := by
    calc _ ≤ ((2*Real.log t)^8)^ℓ :=
          Real.rpow_le_rpow (by positivity) (pow_le_pow_left₀ hl₃ hl₂ 8) hℓ.le
      _ ≤ ((2*Real.log t)^8)^(2:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by linarith)) hℓ'
      _ = _ := by rw [Real.rpow_two]; ring
  rw [h₃]
  calc _ ≤ t^(ℓ/2)*(2^16*(Real.log t)^16) := by gcongr
    _ = _ := by ring

end Kpz.ThermalPressure.Kernel
