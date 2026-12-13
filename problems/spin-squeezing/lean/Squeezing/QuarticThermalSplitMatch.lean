module

public import Squeezing.QuarticThermalShiftEnergy

@[expose] public section

/-!
# Uniform susceptibility at a matched temperature

The Gaussian charge bound in the reference system controls both variants
where the polarized sector has only quartic curvature. The error term
comes from the exponentially small thermal probability of that sector.
-/

noncomputable section
namespace Squeezing.QuarticThermal

open ChainOperators HybridCasimir HybridQuench HybridGibbs Conjecture
open Axial GuardHilbert

variable {N : ℕ} {Edge : Type*} [Fintype Edge] {l r : Edge → Fin N} {J : Edge → ℝ}

theorem axial_form (v : Space N) (hv : ‖v‖ = 1) :
    |expval ((jz N)^2) v| ≤ (N:ℝ)^2/4 := by
  have he : (jz N)^2 = profile N (fun m => 1*m^2) := by
    rw [profile_quadratic,Complex.ofReal_one,one_smul]
  rw [he,abs_of_nonneg]
  · apply le_trans _ (profile_const _ v hv).le
    apply profile_compare
    intro m h
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at h₂
    linarith
  · rw [profile_form]
    exact Finset.sum_nonneg fun _ _ => by positivity

theorem split_axial (hN : 256 ≤ N) (hcut : Polarized.favorable l r J)
    {β : ℝ} (hβ : 0 < β) :
    gibbs (split l r J) ((jz N)^2) β ≤ (N:ℝ)/(2*β) + 1/4 +
      (N:ℝ)^2/4 * rareWeight N β := by
  obtain ⟨s⟩ := split_levels l r J
  have ht := s.charge_bound (by omega) hβ zero_lt_one
  rw [mul_one] at ht
  rw [split_curved]
  exact ht.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (s.split_rare hN hcut hβ.le) (by positivity)) _)

theorem shifted_axial (hN : 256 ≤ N) (hcut : Polarized.favorable l r J)
    {β : ℝ} (hβ : 0 < β) :
    gibbs (shifted l r J) ((jz N)^2) β ≤ (N:ℝ)/(2*β) + 1/4 +
      (N:ℝ)^2 * rareWeight N β := by
  obtain ⟨s⟩ := split_levels l r J
  have h := s.compare_reference hN hcut hβ.le (show 0 ≤ (N:ℝ)^2/4 by positivity)
    ((jz N)^2) ((jz N)^2) axial_form axial_form (fun _ _ => rfl)
  have ha : gibbs (magnet l r J 1) ((jz N)^2) β ≤ (N:ℝ)/(2*β) + 1/4 := by
    simpa only [magnet,mul_one] using positive_axial (by omega) (base_rotational l r J)
      zero_lt_one β hβ
  linarith only [ha,(abs_le.mp h).2]

theorem rareWeight_nonneg (N : ℕ) (β : ℝ) : 0 ≤ rareWeight N β := by
  unfold rareWeight
  positivity

theorem rareWeight_mono (N : ℕ) {β c : ℝ} (hβ : c ≤ β) :
    rareWeight N β ≤ rareWeight N c := by
  unfold rareWeight
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hβ) (by positivity)))
    (by positivity)

/-- A coarse constant uniform in volume and in every $\beta\ge c$. -/
def chargeConstant (c : ℝ) := 1/(2*c) + 1/4 + 2*(144/c)^2

theorem rareWeight_linear (hN : 0 < N) {β c : ℝ} (hc : 0 < c) (hβ : c ≤ β) :
    (N:ℝ)/(2*β) + 1/4 + (N:ℝ)^2 * rareWeight N β ≤ chargeConstant c * N := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have he : c*N/144 ≤ Real.exp (c*N/144) :=
    le_trans (by linarith) (Real.add_one_le_exp _)
  have hu : (N:ℝ) ≤ 144/c * Real.exp (c*N/144) :=
    le_trans (le_of_eq (by field_simp : (N:ℝ) = 144/c*(c*N/144)))
      (mul_le_mul_of_nonneg_left he (by positivity))
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg N) hu 2
  rw [mul_pow,sq (Real.exp _),←Real.exp_add] at hs
  have ht : (N:ℝ)^2 * Real.exp (-c*((N:ℝ)/72)) ≤ (144/c)^2 := by
    rw [neg_mul,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    rwa [show c*N/144+c*N/144 = c*((N:ℝ)/72) by ring] at hs
  have h₁ : (N:ℝ)/(2*β) ≤ 1/(2*c)*N := by
    rw [div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have h₂ : (N:ℝ)^2 * rareWeight N β ≤ 2*(144/c)^2 * N := by
    apply (mul_le_mul_of_nonneg_left (rareWeight_mono N hβ) (sq_nonneg _)).trans
    unfold rareWeight
    have h := mul_le_mul ht (show (N:ℝ)+1 ≤ 2*N by linarith)
      (by positivity) (sq_nonneg _)
    linarith only [h]
  unfold chargeConstant
  linarith only [h₁,h₂,hn]

theorem split_match (hN : 256 ≤ N) {D : ℝ} (hD : 0 ≤ D) (habs : (∑ e, |J e|) ≤ D*N)
    (hneg : Polarized.negativeMass J ≤ N/32) (hcut : Polarized.favorable l r J) :
    let H := split l r J
    ∃ β ∈ Set.Icc (Polarized.hot D) 64, gibbs H H β = expval H (plusX N) ∧
      (N:ℝ)^2/8 ≤ gibbs H (planar N) β ∧
      gibbs H ((jz N)^2) β ≤ chargeConstant (Polarized.hot D)*(N:ℝ) := by
  obtain ⟨β,hβ,he,hp⟩ := split_match_order hN hD habs hneg hcut
  have hc := Polarized.hot_positive hD
  refine ⟨β,hβ,he,hp,?_⟩
  apply (split_axial hN hcut (hc.trans_le hβ.1)).trans
  apply le_trans _ (rareWeight_linear (by omega) hc hβ.1)
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (by linarith only [sq_nonneg (N:ℝ)]) (rareWeight_nonneg _ _)) _

theorem shifted_match (hN : 256 ≤ N) {D : ℝ} (hD : 0 ≤ D) (habs : (∑ e, |J e|) ≤ D*N)
    (hneg : Polarized.negativeMass J ≤ N/32) (hcut : Polarized.favorable l r J) :
    let H := shifted l r J
    ∃ β ∈ Set.Icc (Polarized.hot D) 64, gibbs H H β = expval H (plusX N) ∧
      (N:ℝ)^2/8 ≤ gibbs H (planar N) β ∧
      gibbs H ((jz N)^2) β ≤ chargeConstant (Polarized.hot D)*(N:ℝ) := by
  obtain ⟨β,hβ,he,hp⟩ := shifted_match_order hN hD habs hneg hcut
  have hc := Polarized.hot_positive hD
  exact ⟨β,hβ,he,hp,(shifted_axial hN hcut (hc.trans_le hβ.1)).trans
    (rareWeight_linear (by omega) hc hβ.1)⟩

end Squeezing.QuarticThermal
