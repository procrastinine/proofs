module

public import Squeezing.GraphEnergySharpMismatch
public import Squeezing.GraphEnergyMeanLevel

@[expose] public section

/-!
# A logarithmic comparison invariant under all energy-preserving unitaries

For a product at the stationary polarization, energy conservation transports
both the exact variational value and the second moment of the logarithmic
discrepancy. The latter is bounded by the Frobenius square alone.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open GraphDynamics Layer.Thermal
open ProductEnergy (rms spinLog conserved rms_evolve)

variable {N : ℕ} {P : Mat N} {J Jz β m : ℝ} {U σ G L : Op N}

theorem rms_conserved (hu : U ∈ unitary (Op N)) (hc : Commute U G)
    (σ L : Op N) (q : ℝ) :
    rms (evolve U σ) (evolve U L + (q:ℂ) • (1:Op N) - G) =
      rms σ (L + (q:ℂ) • (1:Op N) - G) := by
  have hh : evolve U (L + (q:ℂ) • 1 - G) =
      evolve U L + evolve U ((q:ℂ) • 1) - evolve U G := by
    simp only [evolve,mul_sub,mul_add,sub_mul,add_mul]
  rw [conserved hu hc,conserved hu (commute_scale (Commute.one_right U) (q:ℂ))] at hh
  rw [←hh,rms_evolve hu]

theorem log_product_transport (h : Regular P 0) (hJz : 0 ≤ Jz) (hJ : Jz < J)
    (hβ : 0 < β) (hm : Phase (β*J/2) m) (hu : U ∈ unitary (Op N))
    (hc : Commute U (xxz 0 J Jz P)) :
    ∃ L : Op N, ∃ d : ProductEnergy.Frame (evolve U (state N (2*m) 0)) L,
      d.density.entropy + mean (evolve U (state N (2*m) 0))
        (((-β:ℝ):ℂ) • xxz 0 J Jz P) = N*pressure (β*J/2) m ∧
      rms (evolve U (state N (2*m) 0)) (L + ((N*pressure (β*J/2) m:ℝ):ℂ) • (1:Op N) -
        ((-β:ℝ):ℂ) • xxz 0 J Jz P)^2 ≤ 72*(β*J/2)^2*frob P := by
  obtain ⟨d⟩ := product_log_frame N hm
  have hg := commute_scale hc ((-β:ℝ):ℂ)
  refine ⟨_,d.transport hu,?_,?_⟩
  · obtain ⟨e,he⟩ := hm.product_trial h (β*Jz/2)
    rw [transported_entropy d hu,orbit_energy hu hg,←score_eq]
    exact he
  rw [rms_conserved hu hg,←score_eq]
  have hj := hJz.trans_lt hJ
  exact mismatch_sq h hm (by positivity) (by positivity) (by gcongr)

theorem log_product_orbit_sq (h : Regular P 0) (hJz : 0 ≤ Jz) (hJ : Jz < J)
    (hβ : 0 < β) (hm : Phase (β*J/2) m) (t : ℝ) :
    let U := propagator (xxz 0 J Jz P) t
    let ρ := evolve U (state N (2*m) 0)
    let G := ((-β:ℝ):ℂ) • xxz 0 J Jz P
    ∃ L : Op N, ∃ d : ProductEnergy.Frame ρ L,
      d.density.entropy + mean ρ G = N*pressure (β*J/2) m ∧
      rms ρ (L + ((N*pressure (β*J/2) m:ℝ):ℂ) • (1:Op N) - G)^2 ≤
        72*(β*J/2)^2*frob P :=
  log_product_transport h hJz hJ hβ hm (propagator_unitary (ferro_symm J Jz P) t)
    (propagator_commutes (Commute.refl _) t)

theorem rate_square (P : Mat N) : frob P ≤ rate P ^ 2 := by
  by_cases hn : 0 < N
  · have hh := (rate_bounds hn P).1
    linarith only [sq_nonneg (rate P-1),hh,frob_nonneg P]
  have he := Nat.eq_zero_of_not_pos hn
  subst N
  simp only [frob,Finset.univ_eq_empty,Finset.sum_empty]
  exact sq_nonneg _

theorem rate_nonneg (P : Mat N) : 0 ≤ rate P := by
  by_cases hn : 0 < N
  · exact le_trans zero_le_one (rate_one hn P)
  have he := Nat.eq_zero_of_not_pos hn
  subst N
  simp [rate,frob]

theorem log_product_orbit (h : Regular P 0) (hJz : 0 ≤ Jz) (hJ : Jz < J)
    (hβ : 0 < β) (hm : Phase (β*J/2) m) (t : ℝ) :
    let U := propagator (xxz 0 J Jz P) t
    let ρ := evolve U (state N (2*m) 0)
    let G := ((-β:ℝ):ℂ) • xxz 0 J Jz P
    ∃ L : Op N, ∃ d : ProductEnergy.Frame ρ L,
      d.density.entropy + mean ρ G = N*pressure (β*J/2) m ∧
      rms ρ (L + ((N*pressure (β*J/2) m:ℝ):ℂ) • (1:Op N) - G) ≤
        9*(β*J/2)*rate P := by
  obtain ⟨L,d,he,hr⟩ := log_product_orbit_sq h hJz hJ hβ hm t
  have hj := hJz.trans_lt hJ
  have hp := rate_nonneg P
  refine ⟨L,d,he,?_⟩
  apply (sq_le_sq₀ Ward.prepared_nonneg (by positivity)).mp
  linarith only [hr,mul_le_mul_of_nonneg_left (rate_square P) (sq_nonneg (β*J/2)),
    mul_nonneg (sq_nonneg (β*J/2)) (sq_nonneg (rate P))]

end Squeezing.GraphEnergy.Sharp
