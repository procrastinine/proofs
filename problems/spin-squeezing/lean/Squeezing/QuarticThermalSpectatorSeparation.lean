module

public import Squeezing.QuarticThermalSpectatorDynamics
public import Squeezing.QuarticThermalArity
public import Squeezing.ThermalSeparation

@[expose] public section

/-!
# Uniformly close equilibrium tests with bounded interaction order

For every fixed positive integer $k$, two families with interactions on
at most $4k+6$ sites have separately energy-matched Gibbs states agreeing
to order $n^{-k}$ on the full operator-norm unit ball. Both have planar
order and bounded charge fluctuations per spin. In the same uniform
polarized quench one family has an all-time noise floor and the other
achieves the optimal power for the quartic profile.
-/

noncomputable section
namespace Squeezing.QuarticThermal.Spectator.Cell

open ChainOperators HybridGibbs Conjecture GuardHilbert

/-- The comparison is between Hamiltonians on the very same $256n$
qubits, both with the original collective spin readout. -/
theorem thermal_separation {n : ℕ} (hN : 1536^5 ≤ sites n) (k : ℕ) :
    let M := sites n
    let H := Hamiltonian n (power k)
    let G := reference n
    let ψ (A : Op M) (s : ℝ) := Protection.schrodinger A s (plusX M)
    ∃ β ∈ Set.Icc (1/68:ℝ) 64, ∃ γ ∈ Set.Icc (1/68:ℝ) 64,
      Order (4*k+6) H ∧ Order 4 G ∧
      H.toLinearMap.IsSymmetric ∧ G.toLinearMap.IsSymmetric ∧
      Commute H (jz M) ∧ Commute G (jz M) ∧
      gibbs H H β = expval H (plusX M) ∧ gibbs G G γ = expval G (plusX M) ∧
      expval H (plusX M) = expval G (plusX M) ∧
      (M:ℝ)^2/8 ≤ gibbs H (planar M) β ∧ (M:ℝ)^2/8 ≤ gibbs G (planar M) γ ∧
      gibbs H ((jz M)^2) β ≤ susceptibility k * M ∧
      gibbs G ((jz M)^2) γ ≤ (M:ℝ)/(2*γ)+1/4 ∧
      (∀ A : Op M, |gibbs H A β - gibbs G A γ| ≤ ‖A‖*(accuracy k/(n:ℝ)^k)) ∧
      (∀ t q : ℝ, squeezeWitness (ψ H t) q → (1:ℝ)/10^24 < q) ∧
      QuarticReadout.optimal G ∧
      squeezeWitness (ψ G ((M:ℝ)^(1/3:ℝ))) (1536/(M:ℝ)^(2/3:ℝ)) ∧
      ∀ s ∈ Set.Icc 0 ((M:ℝ)^(1/3:ℝ)),
        (M:ℝ)/2 - 27*(M:ℝ)^(2/3:ℝ)/2 ≤ expval (jx M) (ψ G s) := by
  have hn : 0 < n := by unfold sites at hN; omega
  obtain ⟨β,hβ,γ,hγ,he,hf,hs,hp,hq,hz,hw,ha⟩ := pair hn k
  obtain ⟨hl,hc⟩ := separation (n:=n) (by omega) k
  obtain ⟨hH,hG⟩ := interaction_order n k
  have hm := admissible hn (power k)
  exact ⟨β,hβ,γ,hγ,hH,hG,hm.symmetric,symmetric _ _ _ _,hm.conserved,conserved _ _ _ _,
    he,hf,hs,hp,hq,hz,hw,ha,hl,QuarticReadout.optimal_power (base_rotational _ _ _) hN,hc⟩

end Squeezing.QuarticThermal.Spectator.Cell
