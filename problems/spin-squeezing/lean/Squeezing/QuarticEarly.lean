module

public import Squeezing.ThermalSeparation

@[expose] public section

/-!
# Reaching the quartic optimum without a loss of polarization

A quadratic coefficient of order N^(-4/5) places the first optimum
at the clock that balances the cubic term of the sine against the
quartic energy. No reduction modulo a revival is needed here.
-/

noncomputable section
namespace Squeezing.QuarticReadout
open ChainOperators GuardHilbert Conjecture ChargeWave Exchange SpinBath
open QuarticThermal Axial HybridGibbs

variable {N : ℕ} {K : Op N} {r d b : ℝ}

theorem early (hK : Rotational K) (hr : 1536 ≤ r) (hn : r^5=N)
    (hd : 0 ≤ d) (hd' : d ≤ r) (hc : |d-r/24| ≤ 7)
    (hb : 0 ≤ b) (he : b*d = 1/(2*r^3)) :
    let ψ s := Protection.schrodinger (K + profile N (potential N b)) s (plusX N)
    squeezeWitness (ψ (d*N)) (10^6/r^4) ∧
      ∀ s ∈ Set.Icc 0 (d*N), (N:ℝ)/2 - 384*r^4 ≤ expval (jx N) (ψ s) := by
  have hp : 0 < r := by linarith
  have hN : 0 < N := Nat.cast_pos (α:=ℝ) |>.mp (by rw [←hn]; positivity)
  have hcom := Rotational.commute_profile hK.z (potential N b)
  dsimp only
  constructor
  · have hz : wave (potential N b) (d*N) = wave (energy r d) 1 := by
      funext m
      unfold wave
      congr 1
      unfold potential energy
      rw [←hn]
      field_simp at he ⊢
      linear_combination -m^2 * r^7 * he
    rw [hK.witness _ hcom,evolution,hz]
    exact (readout hN hr hn hd hd' hc).2
  intro s hs
  have ht : 15*s ≤ 15*r*N :=
    (mul_le_mul_of_nonneg_left hs.2 (by norm_num : (0:ℝ) ≤ 15)).trans
      (by rw [←mul_assoc]; gcongr)
  have hg : b*s ≤ r^2/2 := by
    apply (mul_le_mul_of_nonneg_left hs.2 hb).trans
    rw [←mul_assoc,he,←hn]
    field_simp
    exact le_rfl
  rw [hK.mean_x _ hcom,evolution]
  apply le_trans _ ((RegularProfile.quartic N hb).contrast hN hs.1
    (show 0 ≤ 15*r by positivity) ht rfl)
  have hh := pow_le_pow_left₀ (show 0 ≤ 15*r+2*(b*s) by have := hs.1; positivity)
    (show 15*r+2*(b*s) ≤ 16*r^2 by nlinarith) 2
  linarith only [hh]

def tuned (N : ℕ) := 12 / (N:ℝ)^(4/5:ℝ)

/-- Both claims use the same Hamiltonian and the same initial vector. -/
theorem early_optimal (hK : Rotational K) (hN : 1536^5 ≤ N) :
    let ψ s := Protection.schrodinger (K+profile N (potential N (tuned N))) s (plusX N)
    let T := (N:ℝ)^(6/5:ℝ)/24
    squeezeWitness (ψ T) (10^6/(N:ℝ)^(4/5:ℝ)) ∧
    (∀ s ∈ Set.Icc 0 T, (N:ℝ)/2 - 384*(N:ℝ)^(4/5:ℝ) ≤ expval (jx N) (ψ s)) ∧
    ∀ t q : ℝ, squeezeWitness (ψ t) q → (1/10^24)/(N:ℝ)^(4/5:ℝ) < q := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  let r := (N:ℝ)^(1/5:ℝ)
  have hp : 0 < r := by unfold r; positivity
  have he : r^5=N := by
    unfold r
    rw [←Real.rpow_mul_natCast hn.le]; norm_num
  have hr : 1536 ≤ r := by
    apply le_of_pow_le_pow_left₀ (by decide : 5≠0) hp.le
    rw [he]
    exact_mod_cast hN
  have h4 : (N:ℝ)^(4/5:ℝ) = r^4 := by
    unfold r
    rw [←Real.rpow_mul_natCast hn.le]; norm_num
  have h6 : (N:ℝ)^(6/5:ℝ)/24 = r/24*N := by
    rw [show (6/5:ℝ) = 1/5+1 by norm_num,Real.rpow_add hn,Real.rpow_one]
    unfold r
    ring
  have h := early hK hr he (by positivity : 0≤r/24) (by linarith) (by simp)
      (by unfold tuned; positivity : 0 ≤ tuned N) (by unfold tuned; rw [h4]; field_simp; ring)
  dsimp only
  rw [h6,h4]
  refine ⟨h.1,h.2,?_⟩
  intro t q hw
  have hm : potential N (tuned N) =
      fun m => (tuned N/(N:ℝ))*m^2+(1/(N:ℝ)^3)*m^4 := by
    funext m; unfold potential; ring
  rw [hm] at hw
  rw [←h4]
  exact ChargeWave.mixed_floor hK (by omega) _ _ _ hw

end Squeezing.QuarticReadout
