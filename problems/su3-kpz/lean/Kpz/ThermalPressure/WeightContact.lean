import Kpz.ThermalPressure.WeakRapidity
import Kpz.ThermalPressure.WeightTime

/-!
# Distributional equations for the signed and normalized thermal weights
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open scoped ContDiff
open ThermalHierarchy

variable {F G M X P : Family d} {site : RowIndex d}
variable {D E : (ℝ → ℂ) → ℂ}

/-- The weight as a function on the real rapidity axis. -/
def signedWeight (F : Family d) (r : ℕ) (i : RowIndex d) (u : ℝ) : ℂ :=
  (-1:ℂ)^r / ((2*π:ℝ):ℂ) * species F r i u

/-- A holomorphic continuation with the specified weak jump at the physical site. -/
def ShiftIdentity (site : RowIndex d) (P F : Family d) (c : Flows) (r : ℕ) :=
  ∃ X : Family d, (∀ i (u : ℝ), X i u = signedWeight F r i u) ∧
    WeakGreen site X (P * X) (contact c r)

lemma contact_smul {t : ℝ} (ht : t ≠ 0) (c : Flows) (r : ℕ) :
    contact (t • c) r = (t:ℂ) • contact c r := by
  funext φ
  simp only [contact,Pi.smul_apply,smul_eq_mul,Finsupp.support_smul_eq ht,Finsupp.smul_apply,
    Complex.ofReal_mul,Finset.mul_sum,mul_assoc]

lemma ShiftIdentity.of_scaled {c : Flows} {r : ℕ} {b : ℂ} (hb : b ≠ 0)
    (h : WeakGreen site X (P*X) (b • contact c r))
    (he : ∀ i (u : ℝ), X i u = b * signedWeight F r i u) :
    ShiftIdentity site P F c r := by
  refine ⟨b⁻¹ • X,fun i u => ?_,?_⟩
  · rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,he,inv_mul_cancel_left₀ hb]
  have hs := h.smul b⁻¹
  rw [inv_smul_smul₀ hb,←mul_smul_comm] at hs
  exact hs

lemma piScale_ne : ((2*π:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)

variable {Z : ℝ → Family d} {a c : Flows} {t : ℝ} {atoms : AtomTable}
    {edge : ℕ → ℂ → ℂ} (h : Regular Z) (hm : SourceModel site atoms edge)
    (he : ∀ s, Equation (Z s) (line (source (siteSource site atoms edge) a)
      (source (siteSource site atoms edge) c) s))

include h hm he

theorem tangent_shift (t : ℝ) :
    let Y := tiltJet Z (siteSource site atoms edge) a c t
    ShiftIdentity site (mixedWeight (Y 0)) (Y 1) c 0 := by
  apply ShiftIdentity.of_scaled piScale_ne (weak_tangent h hm he t)
  intro i u
  simp only [signedWeight,pow_zero,species,iteratedDeriv_zero,one_div,
    mul_inv_cancel_left₀ piScale_ne]

omit he
variable (h₀ : ∀ s, Equation (Z s) (line (source (siteSource site atoms edge) 0)
      (source (siteSource site atoms edge) c) s))
include h₀

theorem time_shift (hp : mixedWeight (tiltJet Z (siteSource site atoms edge) 0 c 0 0) =
      priorWeight) (β : ℝ) :
    let M := siteSource site atoms edge
    ShiftIdentity site (mixedWeight (tiltJet Z M 0 c β 0)) (dividedTilt Z M c β) c 1 := by
  dsimp only
  by_cases hβ : β = 0
  · subst β
    have hx := weak_tangent h hm h₀ 0
    dsimp only at hx
    rw [hp] at hx
    have hh := hx.prior_higher 1
    rw [contact_deriv] at hh
    rw [hp,dividedTilt,ite_eq_left rfl]
    apply ShiftIdentity.of_scaled (neg_ne_zero.mpr piScale_ne) hh
    intro i u
    simp only [signedWeight,pow_one,neg_div,one_div,neg_mul,mul_neg,neg_neg,
      mul_inv_cancel_left₀ piScale_ne]
  have hv := weak_rapidity h hm h₀ β
  dsimp only at hv
  rw [zero_add,contact_smul hβ,smul_smul] at hv
  have hb := Complex.ofReal_ne_zero.mpr hβ
  apply ShiftIdentity.of_scaled (mul_ne_zero (neg_ne_zero.mpr piScale_ne) hb) hv
  intro i u
  rw [rapidTilt_axis h hm,signedWeight,dividedTilt,ite_eq_right hβ]
  have hg := (tiltJet_regular h hm 0 c β 0 i u).differentiableAt
  simp only [species,iteratedDeriv_one,Pi.smul_apply,pow_one]
  rw [deriv_const_smul _ hg,smul_eq_mul]
  field_simp [piScale_ne]

end Kpz.ThermalPressure
