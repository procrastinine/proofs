import Kpz.ThermalCorrected.MarkedProduct
import Kpz.ThermalCorrected.SignedGap

/-!
# Momentum and window errors for a stationary spin response

Each term has one distinguished component and a list of ordinary
components. A gap in the sum of absolute transfer weights bounds the
list length and duration. At small momentum the signed amplitude of
the distinguished component saves one power of the spin.
-/

noncomputable section

open Finset Filter MeasureTheory
open scoped Topology

namespace Kpz.ThermalTransport.FiniteRow.Renewal

variable {I J : Type} {n : ℕ} {ρ σ : ℝ}

open Kpz.Setting

variable {p : I → ℂ} {l : I → ℤ} {A B C D k : ℝ}

variable {q : J → ℂ} {m : J → ℕ} {c s : ℝ}

theorem Delayed.list (h : Delayed q (fun j => (m j:ℤ)) A B) (ha : A < 1) :
    Delayed (weight q) (fun w => (duration m w:ℤ)) (1-A)⁻¹ (B/(1-A)^2) ∧
    (∑' w, weight q w) = (1 - ∑' j, q j)⁻¹ := by
  have ht := h.mass.trans_lt ha
  have h₁ := absolute_series h.abs.hasSum ht
  have h₂ : Summable (fun j => ‖q j‖ * (m j:ℝ)) := by
    simpa only [Int.natAbs_natCast] using! h.length
  have h₃ := first_moment h.abs.hasSum ht h₂.hasSum
  refine ⟨⟨h₁.summable,?_,?_,?_⟩,(resolvent h.abs.of_norm.hasSum h.abs.hasSum ht).tsum_eq⟩
  · simpa only [Int.natAbs_natCast] using! h₃.summable
  · rw [h₁.tsum_eq]
    exact (inv_le_inv₀ (sub_pos.mpr ht) (sub_pos.mpr ha)).mpr (sub_le_sub_left h.mass 1)
  · simp only [Int.natAbs_natCast]
    rw [h₃.tsum_eq]
    refine div_le_div₀ h.moment_nonneg ?_ (pow_pos (sub_pos.mpr ha) 2) ?_
    · simpa only [Int.natAbs_natCast] using! h.moment
    · exact pow_le_pow_left₀ (sub_nonneg.mpr ha.le) (sub_le_sub_left h.mass 1) 2

def coefficientCost (D c : ℝ) := D/c + D^2/c^2

theorem Delayed.aggregate (h : Delayed q (fun j => (m j:ℤ)) (1-c/s^2) D)
    (hs : 1 ≤ s) (hc : 0 < c) :
    Delayed (weight q) (fun w => (duration m w:ℤ)) (s^2/c) (D*s^4/c^2) ∧
    (∑' w, weight q w) = (1 - ∑' j, q j)⁻¹ := by
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have h₀ := h.list (sub_lt_self 1 (by positivity))
  rwa [sub_sub_cancel,inv_div,div_pow,div_div_eq_mul_div,← pow_mul s 2 2] at h₀

def stationary (p : I → ℂ) (l : I → ℤ) (q : J → ℂ) (m : J → ℕ) (k : ℝ) (N : ℕ) :=
  finite (amplitudes p (weight q)) (delays l (fun w => (duration m w:ℤ))) k N

theorem estimate (hp : Delayed p l D D)
    (hq : Delayed q (fun j => (m j:ℤ)) (1-c/s^2) D)
    (hs : 1 ≤ s) (hc : 0 < c) (hf : ‖∑' i, p i‖ ≤ D/s) (k : ℝ)
    {N : ℕ} (hn : s^4 ≤ (N:ℝ)) :
    ‖stationary p l q m k N - (∑' i, p i)/(1 - ∑' j, q j)‖ ≤
      coefficientCost D c * (1+|k| *s^3) := by
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hn₀ : 0 < (N:ℝ) := (pow_pos hs₀ 4).trans_le hn
  have hd := hp.mass_nonneg
  obtain ⟨ha,hb⟩ := hq.aggregate hs hc
  have h := hp.finite_product ha k (Nat.cast_pos.mp hn₀)
  rw [hb,← div_eq_mul_inv] at h
  refine h.trans ?_
  rw [show coefficientCost D c * (1+|k| *s^3) =
    coefficientCost D c + |k| *(coefficientCost D c * s^3) by ring]
  refine add_le_add ((div_le_iff₀ hn₀).mpr ?_) (mul_le_mul_of_nonneg_left ?_ (abs_nonneg k))
  · calc
      _ ≤ D*(s^4/c)+D*(D*s^4/c^2) := by gcongr;norm_num
      _ = coefficientCost D c * s^4 := by unfold coefficientCost;ring
      _ ≤ coefficientCost D c * N := by unfold coefficientCost;gcongr
  · calc
      _ ≤ D*(s^3/c)+(D/s)*(D*s^4/c^2) := by gcongr;norm_num
      _ = coefficientCost D c * s^3 := by unfold coefficientCost;field_simp

end Kpz.ThermalTransport.FiniteRow.Renewal
