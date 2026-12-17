import Kpz.ThermalVertex.GateGood
import Kpz.ThermalCurrent.FamilyLoss

/-!
# Thermal response criteria for two-eigenvalue scattering

The exact two-eigenvalue calculation supplies the same four estimates
as the general large-rapidity expansion. In this case all multipliers
Λ ≥ 1 are allowed.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState
open Kpz.ThermalState.Block
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalVertex

variable {N d : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {A : Rep G α} {V : Rep G (Fin d)} {R : Gate α d}
    {s : ℕ} {Λ B t u c C K : ℝ} {v : Fin N → ℝ}

variable {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] {F : LaxData S ι} {H : FamilySize F}

theorem lax_singleton (h : H.Good s) (hx : F.κX ≠ 0)
    (hΛ : 1 ≤ Λ) (hB : 1 ≤ B) (hb : (1+H.hi)/F.κ ≤ B) :
    1 ≤ B * (Λ*s)^2 * (1 - ‖(laxLam F s (Λ*s) : ℂ)‖^2) := by
  have hκ := lax_kappa_pos F hx
  have hw := h.positive
  have hd : 0 < (Λ*s)^2 + F.W s := by positivity
  refine singleton_bound (zero_lt_one.trans_le hB).le (div_nonneg hκ.le hd.le)
    ((div_le_one hd).mpr (h.valid.trans (le_add_of_nonneg_left (sq_nonneg _)))) ?_
  have hsw := pow_le_pow_left₀ h.size.le (le_mul_of_one_le_left h.size.le hΛ) 2
  rw [← mul_div_assoc,le_div_iff₀ hd,one_mul]
  calc
    _ ≤ (1+H.hi) * (Λ*s)^2 := by
      rw [add_mul,one_mul]
      exact add_le_add le_rfl (h.wu.trans (mul_le_mul_of_nonneg_left hsw H.hi_pos.le))
    _ ≤ B * F.κ * (Λ*s)^2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hκ).mp hb) (sq_nonneg _)
    _ = _ := by ring

variable [NeZero d]

theorem lax_loss [Nonempty (ι s)] (h : H.Good s) (h₁ : F.R1) (u : ℝ)
    (hv : v ≠ 0) (hb : H.lossCost v ≤ B) :
    u^2 * vertexCost (laxGate F h₁ s h.start u) ((F.aux s).act v)^2 ≤
      2 * SpinInput.variance (F.aux s) v * B := by
  let x := vertexCost (laxGate F h₁ s h.start u) ((F.aux s).act v)
  have ha : 0 < 2 * SpinInput.variance (F.aux s) v :=
    mul_pos (by norm_num) (mul_pos h.variance (length_pos hv))
  have he := h.loss u hv (l := 1) (h₁ := h₁)
    (x := x^2 / (2 * SpinInput.variance (F.aux s) v))
    (by rw [mul_div_cancel₀ _ ha.ne',one_mul])
  rw [← mul_div_assoc,one_pow,mul_one] at he
  exact ((div_le_iff₀ ha).mp (he.trans hb)).trans_eq (mul_comm _ _)

theorem good_of_lax (H : FamilySize F) (h₁ : F.R1) (hx : F.κX ≠ 0)
    (v : Fin N → ℝ) (hv : v ≠ 0) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (s : ℕ) [Nonempty (ι s)] (h : H.Good s) (Λ : ℝ), 1 ≤ Λ →
      Good S.V v (F.aux s) (laxGate F h₁ s h.start (Λ*s)) s Λ B := by
  let B := max 1 (max (H.spinCost v) (max (H.lossCost v) (max ((1+H.hi)/F.κ)
    (max H.bottom⁻¹ (max H.upper (H.residual * ‖S.V.act v‖))))))
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨B,hB,?_⟩
  intro s _ h Λ hΛ
  refine ⟨hB,?_,lax_loss h h₁ _ hv ?_,?_,?_⟩
  · exact (h.spin v).trans (mul_le_mul_of_nonneg_right
      (by simp [B,le_max_iff]) (Nat.cast_nonneg _))
  · simp [B,le_max_iff]
  · exact ⟨_,chargeGate_lax F h₁ h.start (Λ*s) v,
      lax_singleton h hx hΛ hB (by simp [B,le_max_iff])⟩
  · obtain ⟨hl,hu⟩ := h.pair hΛ
    refine ⟨spinFactor F s (Λ*s),pairFactor F s (Λ*s),errorFactor F s (Λ*s) * ‖S.V.act v‖,
      le_trans ?_ hl,hu.trans ?_,?_,fast_sweep F h₁ h.start _ v⟩
    · have hb : H.bottom⁻¹ ≤ B := by simp [B,le_max_iff]
      simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr (H.bottom_pos hx)) hb
    · simp [B,le_max_iff]
    · rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (h.error hΛ) (norm_nonneg _)).trans
        (by simp [B,le_max_iff])

end Kpz.ThermalVertex
