import Kpz.ThermalVertex.Neighbour

/-!
# Commutation of separated gates at large rapidity

The term proportional to the commutator itself is absorbed when
the rapidity dominates the auxiliary spin. The gain of a power of
that spin is uniform in the length of the chain.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalVertex

theorem absorb {x u t P D C : ℝ} (hx : 0 ≤ x) (hu : u ≠ 0) (ht : 0 ≤ t)
    (h₁ : 2*P*D ≤ C) (h₂ : 2*P*D^2 ≤ C) (hs : C*t ≤ |u|)
    (he : x ≤ P * ((D * (D * t / |u|) + D * t * x) / |u|)) :
    x ≤ C*t/u^2 := by
  have h₀ := abs_pos.mpr hu
  have ha := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right h₁ ht).trans hs) hx
  rw [← mul_div_assoc,le_div_iff₀ h₀,mul_add] at he
  have hb : x * |u| ≤ 2 * (P * (D * (D * t / |u|))) := by linarith
  rw [← sq_abs u,sq,div_mul_eq_div_div,le_div_iff₀ h₀]
  refine hb.trans ?_
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by convert! mul_le_mul_of_nonneg_right h₂ ht using 1; ring) h₀.le

variable {N d : ℕ} {G : LieAlg N} [NeZero d]

theorem commutation (V : Rep G (Fin d)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nonempty α]
      (A : Rep G α) (R : Gate α d) (t u : ℝ),
      0 ≤ t → (∀ a, ‖A.T a‖ ≤ t) → u ≠ 0 → GateAt A V u R.R → C*t ≤ |u| →
      ∀ {n : ℕ} (i j : Fin n), i ≠ j → ‖adM (R.Rg i) (R.Rg j)‖ ≤ C*t/u^2 := by
  obtain ⟨P,hP,h⟩ := amplified V
  let C := max 1 (max (2 * P * scale V) (2 * P * scale V ^ 2))
  have h₁ : 2 * P * scale V ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : 2 * P * scale V ^ 2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  have hV := scale_nonneg V
  refine ⟨C,le_max_left _ _,?_⟩
  intro α _ _ _ A R t u ht hA hu hR hs n i j hij
  have hp := h α (α × Cfg d n) (off R j i) (off_sandwich R hij.symm) R.R
  rw [gate_right hR,map_smul,map_one,map_sub,map_smul,off_one,smul_zero,sub_zero] at hp
  have hf : ‖fun a => off R j i (adM (siteR V a) R.R)‖ ≤
      (scale V * (scale V * t / |u|) + scale V * t * ‖off R j i R.R‖) / |u| :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr (off_estimate hR hu ht hA hij.symm)
  exact absorb (norm_nonneg _) hu ht h₁ h₂ hs (hp.trans (mul_le_mul_of_nonneg_left hf hP₀))

end Kpz.ThermalVertex
