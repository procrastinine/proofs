module

public import Squeezing.QuarticRevival
public import Squeezing.QuarticThermalMatchedDistance
public import Squeezing.MatchedRate

@[expose] public section

/-!
# Exponentially close thermal states and opposite quench behavior

Both Gibbs states have the energy of the same fully polarized input.
The difference in any equilibrium measurement of polynomially bounded
norm is exponentially small. Yet one quench attains the optimum power
for an even quartic charge energy, while the other cannot have gain
diverging with size, even at a recurrence.
-/

noncomputable section
namespace Squeezing.QuarticReadout
open ChainOperators Conjecture GuardHilbert QuarticThermal Axial HybridGibbs

variable {N : ℕ} {K : Op N}

/-- An explicit time of order N^(6/5), independent of the background. -/
def time (N : ℕ) := duration ((N:ℝ)^(1/5:ℝ)) * N

def optimal (H : Op N) : Prop :=
  let ψ t := Protection.schrodinger H t (plusX N)
  (N:ℝ)^(6/5:ℝ)/48 ≤ time N ∧ time N ≤ (N:ℝ)^(6/5:ℝ) ∧
  (N:ℝ)/2 - 384*(N:ℝ)^(4/5:ℝ) ≤ expval (jx N) (ψ (time N)) ∧
  squeezeWitness (ψ (time N)) (10^6/(N:ℝ)^(4/5:ℝ)) ∧
  ∀ t q : ℝ, squeezeWitness (ψ t) q → (1/10^24)/(N:ℝ)^(4/5:ℝ) < q

theorem optimal_power (hK : Rotational K) (hN : 1536^5 ≤ N) :
    optimal (K + profile N (potential N 1)) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  let r := (N:ℝ)^(1/5:ℝ)
  have he : r^5=N := by
    unfold r
    rw [←Real.rpow_mul_natCast hn.le]; norm_num
  have hr : 1536 ≤ r := by
    apply le_of_pow_le_pow_left₀ (by decide : 5≠0) (by unfold r; positivity)
    rw [he]
    exact_mod_cast hN
  have h4 : (N:ℝ)^(4/5:ℝ) = r^4 := by
    unfold r
    rw [←Real.rpow_mul_natCast hn.le]; norm_num
  have h6 : (N:ℝ)^(6/5:ℝ) = r*N := by
    rw [show (6/5:ℝ) = 1/5+1 by norm_num,Real.rpow_add hn,Real.rpow_one]
  obtain ⟨hl,hu,_⟩ := timing hr
  obtain ⟨hx,hw⟩ := revived hK hr he
  unfold optimal
  dsimp only
  rw [h6,h4]
  refine ⟨?_,mul_le_mul_of_nonneg_right hu hn.le,hx,hw,?_⟩
  · rw [time]
    linarith only [mul_le_mul_of_nonneg_right hl hn.le]
  intro t q h
  rw [←h4]
  have hh : potential N 1 = fun m => (1/(N:ℝ))*m^2 + (1/(N:ℝ)^3)*m^4 := by
    funext m; unfold potential; ring
  rw [hh] at h
  exact ChargeWave.mixed_floor hK (by omega) _ _ _ h

/-- The temperatures are selected separately. At the two crossings the
thermal energies also coincide with each other. -/
theorem separation {Edge : Type*} [Fintype Edge] {l r : Edge → Fin N} {J : Edge → ℝ}
    (hN : 1536^5 ≤ N) {D : ℝ} (hD : 0 ≤ D) (habs : (∑ e, |J e|) ≤ D*N)
    (hneg : Polarized.negativeMass J ≤ N/32) (hcut : Polarized.favorable l r J) :
    let H := shifted l r J
    let G := magnet l r J 1
    let c := Polarized.hot D
    ∃ β ∈ Set.Icc c 64, ∃ γ ∈ Set.Icc c 64,
      Commute H (jz N) ∧ Commute G (jz N) ∧
      gibbs H H β = expval H (plusX N) ∧ gibbs G G γ = expval G (plusX N) ∧
      expval H (plusX N) = expval G (plusX N) ∧
      (N:ℝ)^2/8 ≤ gibbs H (planar N) β ∧ (N:ℝ)^2/8 ≤ gibbs G (planar N) γ ∧
      gibbs H ((jz N)^2) β ≤ chargeConstant c * N ∧
      gibbs G ((jz N)^2) γ ≤ (N:ℝ)/(2*γ)+1/4 ∧
      (∀ A : Op N, |gibbs H A β - gibbs G A γ| ≤ ‖A‖*matchingError N D) ∧
      optimal G ∧
      ∀ t q : ℝ, squeezeWitness (Protection.schrodinger H t (plusX N)) q →
        (1:ℝ)/10^24 < q := by
  obtain ⟨β,hβ,γ,hγ,he,hf,hs,hp,hq,hz,hw,hall⟩ := paired_match (by omega) hD habs hneg hcut
  exact ⟨β,hβ,γ,hγ,shifted_conserved _ _ _,conserved _ _ _ _,he,hf,hs,hp,hq,hz,hw,hall,
    optimal_power (base_rotational _ _ _) hN,fun t _ => shifted_floor (by omega) l r J t⟩

end Squeezing.QuarticReadout
