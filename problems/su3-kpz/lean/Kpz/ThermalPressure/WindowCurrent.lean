import Kpz.ThermalPressure.WindowLower

/-!
# The current spectrum near a zero of the time factor

At a rectangular site and an arbitrary inverse temperature the mass of the current spectrum in
the frequency window `[-w, w]` is at most `w + |b|^{4/3} w^{2/3}` up to powers of the
logarithm, uniformly over the momentum. Here `b` is the time factor.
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

/-- **The variance of the integrated current of every flow** at every inverse temperature,
uniformly over the momentum. -/
theorem flow_variance_upper (hc : Periodic.width c + 1 ≤ m) (β : ℝ) {v : Fin n → ℝ}
    (hv : v ≠ 0) : ∃ C : ℝ, 0 < C ∧ ∀ k t : ℝ, 1 ≤ t →
      (siteCharges hS D hc β hv).spectrum.symm.variance k t ≤
        C*((t + (|flowTime hS D c β| *t)^(4/3:ℝ))*Real.log (2+t)^15) := by
  obtain ⟨K,hK,h⟩ := siteVariance_upper hS D hc (β := β) hv
  obtain ⟨b,hb⟩ : ∃ b, b = |flowTime hS D c β| := ⟨_,rfl⟩
  have hb₀ : 0 ≤ b := by rw [hb]; exact abs_nonneg _
  obtain ⟨E,hE⟩ : ∃ E : ℝ, E = 23+10*b := ⟨_,rfl⟩
  have hE₀ : 0 < E := by rw [hE]; positivity
  refine ⟨K*(5000*E^15),by positivity,fun k t ht => ?_⟩
  have ht₀ : 0 < t := by linarith
  obtain ⟨M,hM,h₁,h₂,h₃,h₄⟩ := window_scale hb₀ ht
  rw [← hE] at h₄
  rw [← hb]
  rw [hb] at h₂
  refine (h k M t hM ht₀ h₁ h₂).trans ?_
  have hlog : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  obtain ⟨x,hx⟩ : ∃ x, x = (b*t)^(2/3:ℝ) := ⟨_,rfl⟩
  have hx₂ : x^2 = (b*t)^(4/3:ℝ) := by
    rw [hx,← Real.rpow_natCast,← Real.rpow_mul (by positivity)]; norm_num
  have h₅ : M^4 ≤ 5000*(t + (b*t)^(4/3:ℝ)) := by
    rw [← hx] at h₃
    calc M^4 = (M^2)^2 := by ring
      _ ≤ (50*(Real.sqrt t + x))^2 := pow_le_pow_left₀ (sq_nonneg _) h₃ 2
      _ = 2500*(Real.sqrt t + x)^2 := by ring
      _ ≤ 2500*(2*(Real.sqrt t^2 + x^2)) := mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg (Real.sqrt t - x)]) (by norm_num)
      _ = _ := by rw [Real.sq_sqrt ht₀.le,hx₂]; ring
  calc K*(M^4*(1+Real.log M)^15) ≤
        K*(5000*(t + (b*t)^(4/3:ℝ))*(E*Real.log (2+t))^15) := by gcongr
    _ = _ := by ring

/-- **The current spectrum of every flow in a frequency window** at every inverse
temperature, uniformly over the momentum. -/
theorem flow_current_upper (hc : Periodic.width c + 1 ≤ m) (β : ℝ) {v : Fin n → ℝ}
    (hv : v ≠ 0) : ∃ C : ℝ, 0 < C ∧ ∀ k w : ℝ, 0 < w → w ≤ 1 →
      (siteCharges hS D hc β hv).spectrum.symm.currentMass k w ≤
        C*((w + |flowTime hS D c β|^(4/3:ℝ)*w^(2/3:ℝ))*Real.log (2/w)^15) := by
  obtain ⟨C,hC,h⟩ := flow_variance_upper hS D hc β hv
  refine ⟨2*C*2^15,by positivity,fun k w hw hw₁ => ?_⟩
  obtain ⟨b,hb⟩ : ∃ b, b = |flowTime hS D c β| := ⟨_,rfl⟩
  have hb₀ : 0 ≤ b := by rw [hb]; exact abs_nonneg _
  have ht : 1 ≤ w⁻¹ := (one_le_inv₀ hw).mpr hw₁
  have h₁ := (siteCharges hS D hc β hv).spectrum.symm.mass_le_variance k (inv_pos.mpr hw)
  rw [inv_inv] at h₁
  have h₂ := h₁.trans (h k w⁻¹ ht)
  rw [← hb] at h₂ ⊢
  have hl : Real.log (2+w⁻¹) ≤ 2*Real.log (2/w) := by
    have h₃ : 2+w⁻¹ ≤ (2/w)^2 := by
      rw [div_pow,div_eq_mul_inv,← inv_pow]
      nlinarith
    have h₄ := Real.log_le_log (by positivity) h₃
    rw [Real.log_pow] at h₄
    exact_mod_cast h₄
  have hl₀ : 0 ≤ Real.log (2+w⁻¹) := Real.log_nonneg (by linarith)
  have h₃ : (b*w⁻¹)^(4/3:ℝ)*w^2 = b^(4/3:ℝ)*w^(2/3:ℝ) := by
    rw [Real.mul_rpow hb₀ (by positivity),Real.inv_rpow hw.le,← Real.rpow_neg hw.le,mul_assoc,
      ← Real.rpow_two,← Real.rpow_add hw]
    norm_num
  have h₄ : (siteCharges hS D hc β hv).spectrum.symm.currentMass k w ≤
      2*w^2*(C*((w⁻¹ + (b*w⁻¹)^(4/3:ℝ))*Real.log (2+w⁻¹)^15)) := by
    calc _ = 2*w^2*(w⁻¹^2/2*(siteCharges hS D hc β hv).spectrum.symm.currentMass k w) := by
          field_simp
      _ ≤ _ := by gcongr
  refine h₄.trans ?_
  have h₅ : w^2*(w⁻¹ + (b*w⁻¹)^(4/3:ℝ)) = w + b^(4/3:ℝ)*w^(2/3:ℝ) := by
    rw [mul_add,mul_comm (w^2) ((b*w⁻¹)^(4/3:ℝ)),h₃]
    field_simp
  calc _ = 2*C*((w^2*(w⁻¹ + (b*w⁻¹)^(4/3:ℝ)))*Real.log (2+w⁻¹)^15) := by ring
    _ ≤ 2*C*((w^2*(w⁻¹ + (b*w⁻¹)^(4/3:ℝ)))*(2*Real.log (2/w))^15) := by gcongr
    _ = _ := by rw [h₅]; ring

end Kpz.ThermalPressure.Kernel
