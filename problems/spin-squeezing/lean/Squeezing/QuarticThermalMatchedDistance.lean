module

public import Squeezing.QuarticThermalSplitMatch

@[expose] public section

/-!
# Comparing Gibbs states at separately matched temperatures

The two Hamiltonians have exactly the same polarized energy. At an
inverse temperature where one Gibbs energy matches this value, the
other Gibbs energy misses it by at most an exponentially small amount.
The energy comparison for a change in temperature therefore controls
every bounded observable at the two exact crossings.
-/

noncomputable section
namespace Squeezing.QuarticThermal

open ChainOperators HybridCasimir HybridQuench HybridGibbs Conjecture
open Axial GuardHilbert Distance

variable {N : ℕ} {Edge : Type*} [Fintype Edge] {l r : Edge → Fin N} {J : Edge → ℝ}

def matchingError (N : ℕ) (D : ℝ) :=
  (4+32*(2*D+1))*((N:ℝ)+1)*Real.exp (-Polarized.hot D*N/144)

theorem temperature_error {D β γ X M E : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hβ : β ∈ Set.Icc (Polarized.hot D) 64) (hγ : γ ∈ Set.Icc (Polarized.hot D) 64)
    (hE : |E| ≤ 4*((2*D+1)*N)*rareWeight N β)
    (hX : X^2 ≤ 2*M^2 * |γ-β| * |E|) :
    4*M*rareWeight N β + |X| ≤ M*matchingError N D := by
  let u := Real.exp (-Polarized.hot D*N/144)
  let d := 2*D+1
  have hd : 1 ≤ d := by unfold d; linarith
  have hd' : 0 ≤ d := by positivity
  have hc := Polarized.hot_positive hD
  have hu : 0 < u := Real.exp_pos _
  have hu' : u ≤ 1 := Real.exp_le_one_iff.mpr (by
    apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (by positivity))
  have hr : rareWeight N β ≤ ((N:ℝ)+1)*u^2 := by
    apply (rareWeight_mono N hβ.1).trans
    unfold rareWeight u
    rw [sq (Real.exp _),←Real.exp_add]
    apply le_of_eq
    congr 2
    ring
  have h₁ : 4*M*rareWeight N β ≤ 4*M*((N:ℝ)+1)*u := by
    rw [mul_assoc (4*M)]
    exact mul_le_mul_of_nonneg_left
      (hr.trans (mul_le_mul_of_nonneg_left (by nlinarith : u^2 ≤ u) (by positivity)))
      (by positivity)
  have h₀ : |γ-β| ≤ 64 :=
    abs_le.mpr ⟨by linarith [hβ.2,hγ.1],by linarith [hβ.1,hγ.2]⟩
  have h₂ : |X| ≤ 32*M*d*((N:ℝ)+1)*u := by
    have he := hE.trans (mul_le_mul_of_nonneg_left hr (by positivity))
    have hx := hX.trans (mul_le_mul (mul_le_mul_of_nonneg_left h₀ (by positivity))
      he (abs_nonneg _) (by positivity))
    have ha : d*N ≤ 2*d^2*((N:ℝ)+1) :=
      mul_le_mul (by nlinarith) (by linarith) (by positivity) (by positivity)
    have hs : X^2 ≤ (32*M*d*((N:ℝ)+1)*u)^2 := by
      change X^2 ≤ 2*M^2*64*(4*(d*N)*(((N:ℝ)+1)*u^2)) at hx
      have hb := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ 512*M^2*((N:ℝ)+1)*u^2)
      linarith only [hx,hb]
    exact abs_le_of_sq_le_sq hs (by positivity)
  exact (add_le_add h₁ h₂).trans_eq (by unfold matchingError u d; ring)

/-- The same-temperature energy mismatch is controlled with the
extensive spectral width of the Hamiltonians. -/
theorem shifted_energy_gap (hN : 256 ≤ N) {D : ℝ} (hD : 0 ≤ D) (habs : (∑ e, |J e|) ≤ D*N)
    (hneg : Polarized.negativeMass J ≤ N/32) (hcut : Polarized.favorable l r J)
    {β : ℝ} (hβ : 0 ≤ β) :
    |gibbs (shifted l r J) (shifted l r J) β - gibbs (magnet l r J 1) (magnet l r J 1) β| ≤
      4*((2*D+1)*N)*rareWeight N β := by
  have hn : 0 < N := by omega
  apply shifted_energy_compare hN hcut hβ (by positivity)
  · exact fun v hv => abs_le.mpr ((shifted_bounds hn habs hneg l r).full_width hn hD v hv)
  · exact fun v hv => abs_le.mpr ((bounds hn l r J habs hneg zero_le_one le_rfl).full_width
      hn hD v hv)

/-- Uniform distance bound at any pair of exact crossings inside the
given compact inverse-temperature interval. -/
theorem matched_compare (hN : 256 ≤ N) {D : ℝ} (hD : 0 ≤ D) (habs : (∑ e, |J e|) ≤ D*N)
    (hneg : Polarized.negativeMass J ≤ N/32) (hcut : Polarized.favorable l r J)
    {β γ : ℝ} (hβ : β ∈ Set.Icc (Polarized.hot D) 64)
    (hγ : γ ∈ Set.Icc (Polarized.hot D) 64)
    (he : gibbs (shifted l r J) (shifted l r J) β = expval (shifted l r J) (plusX N))
    (hf : gibbs (magnet l r J 1) (magnet l r J 1) γ = expval (magnet l r J 1) (plusX N))
    (A : Op N) :
    |gibbs (shifted l r J) A β - gibbs (magnet l r J 1) A γ| ≤ ‖A‖*matchingError N D := by
  have ht := (Polarized.hot_positive hD).le.trans hβ.1
  have h₁ := shifted_compare hN hcut ht A
  have h₂ := gibbs_temperature (magnet l r J 1) A (symmetric _ _ _ _) (norm_bound A) β γ
  have hg := shifted_energy_gap hN hD habs hneg hcut ht
  rw [he,shifted_energy (by omega),←hf,abs_sub_comm] at hg
  apply (abs_sub_le _ (gibbs (magnet l r J 1) A β) _).trans
  apply (add_le_add_left h₁ _).trans
  exact temperature_error hD (norm_nonneg A) hβ hγ hg h₂

/-- The unshifted comparison at the inverse temperature selected by
the split Hamiltonian misses the reference energy density by at most
the explicit polarized offset and an exponentially small term. -/
theorem common_energy_density (hN : 256 ≤ N) {D : ℝ} (hD : 0 ≤ D)
    (habs : (∑ e, |J e|) ≤ D*N) (hneg : Polarized.negativeMass J ≤ N/32)
    (hcut : Polarized.favorable l r J) {β : ℝ} (hβ : 0 ≤ β)
    (he : gibbs (split l r J) (split l r J) β = expval (split l r J) (plusX N)) :
    let G := magnet l r J 1
    |gibbs G G β / (N:ℝ) - expval G (plusX N) / (N:ℝ)| ≤
      2*(2*D+1)*rareWeight N β + 1/(4*(N:ℝ)) := by
  have hn : 0 < N := by omega
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  have hg := split_energy_compare hN hcut hβ (show 0 ≤ (2*D+1)*N by positivity)
    (fun v hv => abs_le.mpr ((split_bounds hn habs hneg l r).full_width hn hD v hv))
    (fun v hv => abs_le.mpr ((bounds hn l r J habs hneg zero_le_one le_rfl).full_width
      hn hD v hv))
  rw [he,split_energy] at hg
  dsimp only
  rw [←sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp,polarized_gap hn]
  rw [add_mul,show 1/(4*(N:ℝ))*(N:ℝ) = 1/4 by field_simp]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hg).2],by linarith only [(abs_le.mp hg).1]⟩

/-- Both temperatures exist in the same fixed interval. Each is matched
to its own Hamiltonian, and the two matched energies coincide exactly. -/
theorem paired_match (hN : 256 ≤ N) {D : ℝ} (hD : 0 ≤ D) (habs : (∑ e, |J e|) ≤ D*N)
    (hneg : Polarized.negativeMass J ≤ N/32) (hcut : Polarized.favorable l r J) :
    let H := shifted l r J
    let G := magnet l r J 1
    let c := Polarized.hot D
    ∃ β ∈ Set.Icc c 64, ∃ γ ∈ Set.Icc c 64,
      gibbs H H β = expval H (plusX N) ∧ gibbs G G γ = expval G (plusX N) ∧
      expval H (plusX N) = expval G (plusX N) ∧
      (N:ℝ)^2/8 ≤ gibbs H (planar N) β ∧ (N:ℝ)^2/8 ≤ gibbs G (planar N) γ ∧
      gibbs H ((jz N)^2) β ≤ chargeConstant c * N ∧
      gibbs G ((jz N)^2) γ ≤ (N:ℝ)/(2*γ)+1/4 ∧
      ∀ A : Op N, |gibbs H A β - gibbs G A γ| ≤ ‖A‖*matchingError N D := by
  obtain ⟨β,hβ,he,hp,hz⟩ := shifted_match hN hD habs hneg hcut
  obtain ⟨γ,hγ,hf,hq,_,ha⟩ := thermal_match hN l r J hD habs hneg hcut zero_le_one (le_refl 1)
  have hs := ha zero_lt_one
  rw [mul_one] at hs
  exact ⟨β,hβ,γ,hγ,he,hf,shifted_energy (by omega) _ _ _,hp,hq,hz,hs,
    matched_compare hN hD habs hneg hcut hβ hγ he hf⟩

/-- The comparison remains summably small even for observables whose
norms grow like an arbitrary fixed power of the system size. -/
theorem matchingError_summable {D : ℝ} (hD : 0 ≤ D) (k : ℕ) :
    Summable (fun n : ℕ => (n:ℝ)^k * matchingError n D) := by
  have hc : 0 < Polarized.hot D / 144 := div_pos (Polarized.hot_positive hD) (by norm_num)
  have h := (Real.summable_pow_mul_exp_neg_nat_mul (k+1) hc).add
    (Real.summable_pow_mul_exp_neg_nat_mul k hc)
  apply (h.mul_left (4+32*(2*D+1))).congr
  intro n
  unfold matchingError
  rw [show -(Polarized.hot D/144) * n = -Polarized.hot D*n/144 by ring,pow_succ]
  ring

end Squeezing.QuarticThermal
