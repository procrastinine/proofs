import Kpz.ThermalCurrent.CurrentFactor
import Kpz.ThermalCurrent.UniformFactor

/-!
# Uniformity of the thermal current coefficient

For u = Λs, the marked current is of order 1/(Λ³s). The normalization
by the physical susceptibility and the mean block length preserves
the positive multiplier of the equilibrium overlap. The relative
scale of the error is at most a constant times 1/Λ.
-/


noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Filter Topology Kpz.ThermalState.Block Kpz.ThermalTransport ScalarBlock


variable {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] {s : ℕ} (F : LaxData S ι)
    (h₁ : F.R1) (hs : 1 ≤ s) (u : ℝ)


namespace FamilySize

variable {F} {H : FamilySize F} {Λ : ℝ}


variable {k D p m χ c : ℝ} {J : ℂ} {L : Law} {g : ℂ →L[ℂ] ℂ}

theorem normalize_current {s b : ℝ}
    (hΛ : 1 ≤ Λ) (hs : 0 < s) (hp : 0 < χ) (hf : ‖g 1 * (χ:ℂ) - (b:ℂ)*J‖ ≤ p) :
    ‖(((L.c⁻¹ / χ) * (Λ^3*s*b) : ℝ):ℂ)*J - rescale L Λ s g 1‖ ≤
      L.c⁻¹ / χ * (Λ^3*s*p) := by
  have hc := L.cpos
  have hΛ' := zero_lt_one.trans_le hΛ
  have hn : (χ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [norm_sub_rev,show rescale L Λ s g 1 - (((L.c⁻¹ / χ) * (Λ^3*s*b) : ℝ):ℂ)*J =
    ((L.c⁻¹ / χ * (Λ^3*s):ℝ):ℂ) * (g 1 * (χ:ℂ) - (b:ℂ)*J) by
      rw [rescale,_root_.smul_apply,smul_eq_mul]
      push_cast
      field_simp, norm_mul, Complex.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hf (by positivity) |>.trans_eq (by ring)

theorem Good.local_error (h : H.Good s) (hΛ : 1 ≤ Λ) (hs : Λ^2 ≤ s)
    (hk : |k| * (Λ*s)^2 ≤ 1) (hp : 0 ≤ p) (hm : 0 ≤ m) :
    Λ^3 * s * (|k| * p + errorFactor F s (Λ*s) * m) ≤
      (p + H.residual*m)/Λ := by
  rw [le_div_iff₀ (zero_lt_one.trans_le hΛ)]
  nlinarith only [mul_le_mul_of_nonneg_right (phase_small hΛ hs hk) hp,
    mul_le_mul_of_nonneg_right (h.error hΛ) hm]

/-- The two bounds on the local functional use a single constant. -/
def localCost (H : FamilySize F) (L : Law) (χ p m : ℝ) (J : ℂ) :=
  L.c⁻¹ / χ * (p + H.residual*m) + L.c⁻¹ / χ * H.upper * ‖J‖

theorem Good.local_estimates (h : H.Good s) (hx : F.κX ≠ 0)
    (hΛ : 1 ≤ Λ) (hs : Λ^2 ≤ s) (hk : |k| * (Λ*s)^2 ≤ 1)
    (hc : 0 < χ) (hp : 0 ≤ p) (hm : 0 ≤ m)
    (hd : H.localCost L χ p m J ≤ D)
    (hf : ‖g 1 * (χ:ℂ) - (pairFactor F s (Λ*s):ℂ)*J‖ ≤
      |k| * p + errorFactor F s (Λ*s) * m) :
    ∃ a : ℝ, L.c⁻¹/χ * H.bottom ≤ |a| ∧
      ‖rescale L Λ s g 1‖ ≤ D ∧ ‖(a:ℂ)*J - rescale L Λ s g 1‖ ≤ D/Λ := by
  have hL := L.cpos
  have hh := H.upper_pos hx
  have hr := H.residual_nonneg
  have hΛ' := zero_lt_one.trans_le hΛ
  obtain ⟨hl,hu⟩ := h.pair hΛ
  let a := L.c⁻¹ / χ * (Λ^3*s*pairFactor F s (Λ*s))
  let E := L.c⁻¹/χ * (p + H.residual*m)
  have hb' : L.c⁻¹/χ * H.bottom ≤ |a| := by
    rw [show |a| = _ from abs_mul _ _,abs_of_pos (show 0 < L.c⁻¹/χ by positivity)]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  have ha' : |a| ≤ L.c⁻¹/χ * H.upper := by
    rw [show |a| = _ from abs_mul _ _,abs_of_pos (show 0 < L.c⁻¹/χ by positivity)]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  have he : ‖(a:ℂ)*J - rescale L Λ s g 1‖ ≤ E/Λ := by
    refine (normalize_current hΛ h.size hc hf).trans ?_
    unfold E
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h.local_error hΛ hs hk hp hm) (by positivity)
  have he' : E/Λ ≤ E := div_le_self (by unfold E; positivity) hΛ
  refine ⟨a,hb',?_,he.trans (div_le_div_of_nonneg_right ?_ hΛ'.le)⟩
  · rw [norm_sub_rev] at he
    have ha₁ : ‖(a:ℂ)*J‖ ≤ L.c⁻¹ / χ * H.upper * ‖J‖ := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ha' (norm_nonneg _)
    exact (norm_le_norm_sub_add _ _).trans ((add_le_add (he.trans he') ha₁).trans hd)
  · exact (le_add_of_nonneg_right (by positivity)).trans hd

end FamilySize
end Kpz.ThermalCurrent
