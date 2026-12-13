module

public import Squeezing.QuarticThermalAdjustedDistance
public import Squeezing.QuarticThermalSplitMatch

@[expose] public section

/-!
# Stability at the two exact energy crossings

At each inverse temperature the isotropic Gibbs mean of the modulation
controls the error. To compare the two exact energy matches it suffices
to pay one extra factor of the volume before taking the square root.
-/

noncomputable section
namespace Squeezing.QuarticThermal

open ChainOperators HybridCasimir HybridQuench HybridGibbs Conjecture Axial GuardHilbert
open Distance

variable {N : ℕ} {Edge : Type*} [Fintype Edge] {l r : Edge → Fin N} {J : Edge → ℝ}
  {K U : Op N}

theorem adjusted_axial (hN : 256 ≤ N) (h : Modulation K U)
    {β : ℝ} (hβ : β ∈ Set.Ioc (0:ℝ) 64) :
    gibbs (adjusted K U) ((jz N)^2) β ≤ (N:ℝ)/(2*β) + 1/4 +
      8*(N:ℝ)^2*(transferCost N*gibbs K U β) := by
  have he := adjusted_compare_form hN h ⟨hβ.1.le,hβ.2⟩ ((jz N)^2) (by positivity) axial_form
  have hs := positive_axial (by omega) h.base zero_lt_one β hβ.1
  rw [mul_one] at hs
  linarith only [hs,(abs_le.mp he).2]

def adjustedError (N : ℕ) (D x : ℝ) :=
  2*(32*x)^2 + 256*(32*(2*D+1)+1)*N*x

theorem adjusted_matched_compare (hN : 256 ≤ N) {D : ℝ} (hD : 0 ≤ D)
    (habs : (∑ e, |J e|) ≤ D*N) (hneg : Polarized.negativeMass J ≤ N/32)
    (h : Modulation (base l r J) U)
    {β γ : ℝ} (hβ : β ∈ Set.Icc (0:ℝ) 64) (hγ : γ ∈ Set.Icc (0:ℝ) 64)
    (he : gibbs (adjusted (base l r J) U) (adjusted (base l r J) U) β =
      expval (adjusted (base l r J) U) (plusX N))
    (hf : gibbs (magnet l r J 1) (magnet l r J 1) γ = expval (magnet l r J 1) (plusX N))
    {x : ℝ} (hx : transferCost N * gibbs (base l r J) U β ≤ x) (A : Op N) :
    (gibbs (adjusted (base l r J) U) A β - gibbs (magnet l r J 1) A γ)^2 ≤
      ‖A‖^2 * adjustedError N D x := by
  have hd : |γ-β| ≤ 64 :=
    abs_le.mpr ⟨by linarith [hβ.2,hγ.1],by linarith [hβ.1,hγ.2]⟩
  have h₁ : |gibbs (adjusted (base l r J) U) A β - gibbs (magnet l r J 1) A β| ≤ 32*‖A‖*x := by
    apply (adjusted_compare hN h hβ A).trans
    rw [mul_assoc (32*‖A‖)]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  have h₂ : |gibbs (magnet l r J 1) (magnet l r J 1) β -
      gibbs (magnet l r J 1) (magnet l r J 1) γ| ≤ (32*((2*D+1)*N)+N)*x := by
    rw [hf,←adjusted_energy (by omega) h,←he,abs_sub_comm]
    apply (adjusted_energy_gap hN hD habs hneg h hβ).trans
    rw [mul_assoc (32*((2*D+1)*N)+N)]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  have h₃ := (gibbs_temperature (magnet l r J 1) A (symmetric _ _ _ _) (norm_bound A) β γ).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hd (by positivity)) h₂ (abs_nonneg _) (by positivity))
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  rw [sq_abs] at h₄
  unfold adjustedError
  have hz := sq_nonneg ((gibbs (adjusted (base l r J) U) A β - gibbs (magnet l r J 1) A β) -
    (gibbs (magnet l r J 1) A β - gibbs (magnet l r J 1) A γ))
  linarith only [h₃,h₄,hz]

/-- A single isotropic expectation bound gives exact energy matches,
order, a charge-moment bound, and a comparison uniform in the test
observable. -/
theorem adjusted_pair (hN : 256 ≤ N) {D : ℝ} (hD : 0 ≤ D)
    (habs : (∑ e, |J e|) ≤ D*N) (hneg : Polarized.negativeMass J ≤ N/32)
    (hcut : Polarized.favorable l r J) (h : Modulation (base l r J) U)
    {x : ℝ} (hx : ∀ β ∈ Set.Icc (Polarized.hot D) 64,
      transferCost N * gibbs (base l r J) U β ≤ x) :
    let H := adjusted (base l r J) U
    let G := magnet l r J 1
    let c := Polarized.hot D
    ∃ β ∈ Set.Icc c 64, ∃ γ ∈ Set.Icc c 64,
      gibbs H H β = expval H (plusX N) ∧ gibbs G G γ = expval G (plusX N) ∧
      expval H (plusX N) = expval G (plusX N) ∧
      (N:ℝ)^2/8 ≤ gibbs H (planar N) β ∧ (N:ℝ)^2/8 ≤ gibbs G (planar N) γ ∧
      gibbs H ((jz N)^2) β ≤ (N:ℝ)/(2*β)+1/4+8*(N:ℝ)^2*x ∧
      gibbs G ((jz N)^2) γ ≤ (N:ℝ)/(2*γ)+1/4 ∧
      ∀ A : Op N, (gibbs H A β - gibbs G A γ)^2 ≤ ‖A‖^2*adjustedError N D x := by
  obtain ⟨β,hβ,he,hp⟩ := adjusted_match hN hD habs hneg hcut h
  obtain ⟨γ,hγ,hf,hq,_,ha⟩ := thermal_match hN l r J hD habs hneg hcut zero_le_one (le_refl 1)
  have hs := ha zero_lt_one
  rw [mul_one] at hs
  have hc := Polarized.hot_positive hD
  have ht := hc.trans_le hβ.1
  refine ⟨β,hβ,γ,hγ,he,hf,adjusted_energy (by omega) h,hp,hq,?_,hs,?_⟩
  · apply (adjusted_axial hN h ⟨ht,hβ.2⟩).trans
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hx β hβ) (by positivity)) _
  · exact adjusted_matched_compare hN hD habs hneg h ⟨ht.le,hβ.2⟩
      ⟨hc.le.trans hγ.1,hγ.2⟩ he hf (hx β hβ)

end Squeezing.QuarticThermal
