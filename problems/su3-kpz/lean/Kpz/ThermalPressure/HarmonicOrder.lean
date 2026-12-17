import Kpz.ThermalPressure.Harmonic

/-!
# Comparing the exact adjoint solution with the common denominator
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


variable {f g : ScalarField} {k : ℕ}

lemma thin_tail (h : Fraction k f) : TailBound k f := by
  obtain ⟨C,L,hC,he⟩ := h.uniform
  obtain ⟨D,M,hD,hd⟩ := (h.diff 1 0).uniform
  refine ⟨C+D,max L M,by positivity,fun n z hc hs => ?_⟩
  have h₁ := he n z hc ((le_max_left _ _).trans hs)
  have h₂ := hd n z hc ((le_max_right _ _).trans hs)
  have ht : 1 ≤ extent n z := le_trans (by simp) (extent_width n z)
  have hu : 1 ≤ (n:ℝ)+1 := by simp
  have hp := extent_pos n z
  simp only [Pi.sub_apply,ThermalState.Fusion.translate,add_zero] at h₂
  constructor
  · rw [le_div_iff₀ (by positivity)]
    exact h₁.trans ((le_add_of_nonneg_right hD).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hu)))
  · rw [le_div_iff₀ (by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (Nat.le_succ _))
        (norm_nonneg _)) (h₂.trans ((le_add_of_nonneg_left hC).trans
      (le_mul_of_one_le_right (by positivity) hu)))

lemma sub_tail (hf : TailBound k f) (hg : TailBound k g) : TailBound k (f-g) := by
  obtain ⟨C,L,hC,he⟩ := hf
  obtain ⟨D,M,hD,hd⟩ := hg
  refine ⟨C+D,max L M,by positivity,fun n z hc hs => ?_⟩
  have h₁ := he n z hc ((le_max_left _ _).trans hs)
  have h₂ := hd n z hc ((le_max_right _ _).trans hs)
  simp only [Pi.sub_apply,add_mul,add_div]
  refine ⟨(norm_sub_le ..).trans (add_le_add h₁.1 h₂.1),?_⟩
  rw [sub_sub_sub_comm]
  exact (norm_sub_le ..).trans (add_le_add h₁.2 h₂.2)

lemma size_tail (h : Fraction k f) (a : Jet.Plane d) :
    TailBound k (fun n z => (size d n:ℂ)* f n z) := by
  refine (sub_tail (h.mass a) (thin_tail (h.smul (amplitude a:ℂ)))).congr ?_
  exact Large.of_forall fun _ _ => by simp [massFactor,add_mul]

def principalDiff (a : Jet.Plane d) (n : ℕ) (z : ℂ) :=
  harmonic (a,n) z - leading (a,n) z

def principalFactor (a : Jet.Plane d) : ScalarField :=
  ((amplitude a:ℂ)/d) • (reduced d (view (seed d) a) -
    (d:ℂ)⁻¹ • (inversePole (height a) * inversePole (height a)))

lemma factor_order (a : Jet.Plane d) :
    Fraction 5 (principalFactor a) := by
  have h := inversePole_order (height a)
  exact (((seed_principal a).sub ((h.mul h).remainder.smul (d:ℂ)⁻¹)).congr
    (Large.of_forall fun n z => by
      simp [ThermalState.Fusion.principal];ring)).smul _

lemma factor_identity (a : Jet.Plane d) (n : ℕ) (z : ℂ) :
    principalDiff a n z = (size d n:ℂ) * principalFactor a n z := by
  have hn : (size d n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (size_pos _ _).ne'
  have he : variance (a,n) = amplitude a * size d n / (d:ℝ)^2 :=
    by unfold variance size width;dsimp;ring
  simp only [principalDiff,harmonic,leading,principalFactor,reduced,Pi.smul_apply,Pi.sub_apply,
    Pi.mul_apply,smul_eq_mul,he]
  push_cast
  rw [←quadratic_eq a n z]
  simp only [div_eq_mul_inv,←inv_pow]
  rw [mul_sub,mul_sub]
  congr 1
  · field_simp
  ring

lemma principal_tail (a : Jet.Plane d) : TailBound 5 (principalDiff a) := by
  rw [show principalDiff a = fun n z => (size d n:ℂ) * principalFactor a n z from
    funext fun n => funext fun z => factor_identity a n z]
  exact size_tail (factor_order a) a

end Kpz.ThermalPressure
