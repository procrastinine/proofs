module

public import Squeezing.QuarticThermalSpectatorMatch
public import Squeezing.SplitDynamics
public import Squeezing.ProfileRate

@[expose] public section

/-!
# Opposite quench behavior with uniformly close equilibrium tests

For a fixed power of the spectator Casimir, the prepared vector always
has zero quadratic curvature. Its noise floor therefore persists at all
times. In the comparison model the cubic time scale gives the usual
$N^{-2/3}$ readout with high polarization throughout the quench.
-/

noncomputable section
namespace Squeezing.QuarticThermal

open ChainOperators HybridCasimir HybridQuench HybridGibbs Conjecture GuardHilbert
open Axial ChargeWave

variable {N : ℕ} {Edge : Type*} [Fintype Edge] {l r : Edge → Fin N} {J : Edge → ℝ}
  {U : Op N}

theorem adjusted_floor (hN : 10^10 ≤ N) (h : Modulation (base l r J) U)
    (t : ℝ) {q : ℝ}
    (hw : squeezeWitness (Protection.schrodinger (adjusted (base l r J) U) t (plusX N)) q) :
    (1:ℝ)/10^24 < q := by
  refine vanishing_floor hN h.conserved (e:=(-1/(N:ℝ))*((N:ℝ)*(N+2)/4)+1/4) ?_ t hw
  rw [h.initial,base_plus,Complex.ofReal_add,add_smul]
  abel

theorem reference_cubic (hN : 10^10 ≤ N) (l r : Edge → Fin N) (J : Edge → ℝ) :
    let ψ s := Protection.schrodinger (magnet l r J 1) s (plusX N)
    squeezeWitness (ψ ((N:ℝ)^(1/3:ℝ))) (1536/(N:ℝ)^(2/3:ℝ)) ∧
    ∀ s ∈ Set.Icc 0 ((N:ℝ)^(1/3:ℝ)),
      (N:ℝ)/2 - 27*(N:ℝ)^(2/3:ℝ)/2 ≤ expval (jx N) (ψ s) := by
  have hn : 0 < N := by omega
  have ht : (10^10:ℝ) ≤ N := by exact_mod_cast hN
  let g := (N:ℝ)^(1/3:ℝ)
  have hg : 0 < g := by unfold g; positivity
  have he : g^2 = (N:ℝ)^(2/3:ℝ) := by
    unfold g
    rw [←Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hc : g^3 = N := by
    unfold g
    rw [←Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hl : 54 ≤ g := by
    by_contra! h
    linarith only [hc,ht,pow_lt_pow_left₀ h hg.le (by norm_num : 3 ≠ 0)]
  have hd : 15 ≤ 1*(N:ℝ)^(2/3:ℝ) := by rw [←he]; nlinarith
  simpa only [div_one,magnet] using
    (RegularProfile.quartic N zero_le_one).cubic hn (base_rotational l r J) zero_lt_one hl hd

namespace Spectator.Cell

/-- For the same sample sizes and the same preparation, the two
dynamical conclusions contrast with the uniform Gibbs comparison. -/
theorem separation {n : ℕ} (hN : 10^10 ≤ sites n) (k : ℕ) :
    let M := sites n
    let H := Hamiltonian n (power k)
    let G := reference n
    let ψ (A : Op M) (s : ℝ) := Protection.schrodinger A s (plusX M)
    (∀ t q : ℝ, squeezeWitness (ψ H t) q → (1:ℝ)/10^24 < q) ∧
    squeezeWitness (ψ G ((M:ℝ)^(1/3:ℝ))) (1536/(M:ℝ)^(2/3:ℝ)) ∧
    ∀ s ∈ Set.Icc 0 ((M:ℝ)^(1/3:ℝ)),
      (M:ℝ)/2 - 27*(M:ℝ)^(2/3:ℝ)/2 ≤ expval (jx M) (ψ G s) := by
  have hn : 0 < n := by unfold sites at hN; omega
  exact ⟨fun t _ hw => adjusted_floor hN (admissible hn (power k)) t hw,
    reference_cubic hN _ _ _⟩

end Spectator.Cell
end Squeezing.QuarticThermal
