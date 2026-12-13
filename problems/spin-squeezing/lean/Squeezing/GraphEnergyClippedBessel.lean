module

public import Squeezing.GraphEnergyClippedEstimate
public import Squeezing.GraphEnergyClippedModes

@[expose] public section

/-!
# Bessel's bound for a low-frequency window

If a character varies little on a set S, its real average over S is
large. Orthogonality bounds the sum of squares of all those averages
by the reciprocal spatial density of S.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset
open scoped ComplexConjugate

variable {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
open scoped Classical
variable {A : Mode Γ → ℝ} {E g μ : ℝ}


def window (S : Finset Γ) (k : Mode Γ) := (∑ x ∈ S, (k x).re)/S.card

theorem window_total (S : Finset Γ) :
    ∑ k, (window S k)^2 ≤ volume Γ/S.card := by
  let z := fun i : Γ => if i ∈ S then (1:ℝ) else 0
  have he : ∑ k, ‖transform z k‖^2 = (S.card:ℝ)*volume Γ := by
    have ht := parseval z
    rw [show (∑ i, (z i)^2) = (S.card:ℝ) by simp [z]] at ht
    simp only [intensity,←sum_div] at ht
    exact (div_eq_iff (vol_pos Γ).ne').mp ht
  have hf (k : Mode Γ) : (window S k)^2 ≤ ‖transform z k‖^2/(S.card:ℝ)^2 := by
    have hx : transform z k = ∑ x ∈ S, k x := by simp [transform,z,apply_ite]
    rw [window,div_pow,hx,←Complex.re_sum]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
  refine (sum_le_sum fun k _ => hf k).trans_eq ?_
  rw [←sum_div,he]
  by_cases hx : S.card = 0
  · simp [hx]
  field_simp

theorem window_univ {k : Mode Γ} (hk : k ≠ 0) : window univ k = 0 := by
  rw [window,←Complex.re_sum,AddChar.sum_eq_ite,ite_eq_right hk,Complex.zero_re,zero_div]

omit [Fintype Γ] in
theorem window_large {S : Finset Γ} (hs : 0 < S.card) {k : Mode Γ}
    (h : ∑ x ∈ S, step x k ≤ (S.card:ℝ)/2) : 1/2 ≤ window S k := by
  have hc : 0 < (S.card:ℝ) := by exact_mod_cast hs
  rw [window,le_div_iff₀ hc]
  simp only [step,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at h
  linarith only [h]

namespace Walk
variable (p : Walk Γ)

def truncated (μ t : ℝ) := ∑ k, min t (p.inverse μ k)

theorem truncated_le (μ t : ℝ) : p.truncated μ t ≤ volume Γ * t := by
  refine (sum_le_sum fun k _ => min_le_left t (p.inverse μ k)).trans_eq ?_
  rw [sum_const,card_univ,AddChar.card_eq,nsmul_eq_mul,volume]

theorem inverse_small (hμ : 0 ≤ μ) {t : ℝ} (ht : 0 < t) {k : Mode Γ}
    (h : t < p.inverse μ k) : k ≠ 0 ∧ t*p.rate k < 1 := by
  rw [inverse] at h
  split at h
  · exact False.elim (ht.not_ge h.le)
  rename_i hk
  have hr : 0 ≤ p.rate k+μ := add_nonneg (p.rate_nonneg k) hμ
  have hh : p.rate k+μ ≠ 0 := by rintro hz; rw [hz,inv_zero] at h;exact ht.not_ge h.le
  have hu := (lt_inv_comm₀ ht (hr.lt_of_ne (Ne.symm hh))).mp h
  rw [←one_div,lt_div_iff₀ ht] at hu
  exact ⟨hk,by linarith only [hu,mul_nonneg ht.le hμ]⟩

theorem truncated_step (hμ : 0 ≤ μ) (S : Finset Γ) {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u)
    (h : ∀ k : Mode Γ, t*p.rate k < 1 → 1/2 ≤ window S k) :
    p.truncated μ u ≤ p.truncated μ t + 4*u*(volume Γ/S.card) := by
  have hs := mul_le_mul_of_nonneg_left (window_total S) (show 0 ≤ 4*u by positivity)
  refine le_trans ?_ (add_le_add le_rfl hs)
  rw [truncated,truncated,Finset.mul_sum,←sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rcases le_total (p.inverse μ k) t with hx|hx
  · rw [min_eq_right hx]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right (by positivity))
  by_cases he : t = p.inverse μ k
  · rw [he,min_self]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right (by positivity))
  have hv := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2)
    (h k (p.inverse_small hμ ht (hx.lt_of_ne he)).2) 2
  rw [min_eq_left hx]
  exact (min_le_left _ _).trans (by linarith only [ht,mul_le_mul_of_nonneg_left hv hu])


theorem truncated_univ (hμ : 0 ≤ μ) {t : ℝ} (ht : 0 < t)
    (h : ∀ k : Mode Γ, t*p.rate k < 1 → 1/2 ≤ window univ k) : p.truncated μ t = p.trace μ := by
  refine sum_congr rfl fun k _ => min_eq_right ?_
  by_contra! hh
  obtain ⟨hk,h₁⟩ := p.inverse_small hμ ht hh
  have h₂ := h k h₁
  rw [window_univ hk] at h₂
  norm_num at h₂

end Walk


end Squeezing.GraphEnergy.Clipped
