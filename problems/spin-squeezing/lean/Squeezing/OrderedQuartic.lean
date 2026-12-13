module

public import Squeezing.AllTime
public import Squeezing.EnergyScale

@[expose] public section

/-!
# A thermally ordered magnet with no scalable polarized quench

The interactions are fixed antiferromagnetic dimers, a collective spin
energy and a quartic easy-plane penalty. An arbitrarily small change of
energy units along a subsequence allows one fixed inverse temperature.
The obstruction to squeezing itself applies at all times in the original
units and on all sufficiently large volumes.
-/

noncomputable section
namespace Squeezing.QuarticThermal
open ChainOperators GuardHilbert Conjecture HybridGibbs Filter EnergyScale
open scoped Topology

variable {N : ℕ} {K : Op N}

theorem pure_floor (hN : 10^10 ≤ N) (hK : Rotational K) (t : ℝ) {q : ℝ}
    (h : squeezeWitness (Protection.schrodinger
      (K+Axial.profile N (potential N 0)) t (plusX N)) q) :
    (1:ℝ)/10^24 < q := by
  have hf : potential N 0 = fun m => (1/(N:ℝ)^3)*m^4 := by
    rw [zero_curvature]; funext m; ring
  rw [hf] at h
  exact ChargeWave.quartic_floor hK hN _ t h

/-- Exact energy matching and the all-time obstruction in the same finite
system. The inverse temperature is selected within a common interval. -/
theorem ordered_floor {Edge : Type*} [Fintype Edge] (hN : 10^10 ≤ N)
    (l r : Edge → Fin N) (J : Edge → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (habs : (∑ e, |J e|) ≤ D*N) (hneg : Polarized.negativeMass J ≤ N/32)
    (hcut : Polarized.favorable l r J) :
    let H := magnet l r J 0
    Commute H (jz N) ∧
    (∃ β ∈ Set.Icc (Polarized.hot D) 64, gibbs H H β = expval H (plusX N) ∧
      (N:ℝ)^2/8 ≤ gibbs H (planar N) β ∧
      gibbs H ((jz N)^2) β ≤
        Real.exp (1/4)*((N:ℝ)*Real.sqrt N/(2*Real.sqrt (Polarized.hot D))+1/4)) ∧
    ∀ t q : ℝ, squeezeWitness (Protection.schrodinger H t (plusX N)) q →
      (1:ℝ)/10^24 < q := by
  obtain ⟨β,hβ,he,hp,hq,_⟩ := thermal_match (by omega) l r J hD habs hneg hcut
    (b:=0) le_rfl zero_le_one
  exact ⟨conserved _ _ _ _,⟨β,hβ,he,hp,hq⟩,fun t _ => pure_floor hN (base_rotational _ _ _) t⟩

def cells (b : ℝ) : Family where
  sites k := 64*(k+4)
  growing := tendsto_atTop.2 fun n => by
    filter_upwards [eventually_ge_atTop n] with k hk
    change n ≤ 64*(k+4)
    omega
  H k := magnet (Dimers.left (k+4)) (Dimers.right (k+4)) (Dimers.weight (k+4)) b
  hermitian _ := symmetric _ _ _ _

theorem cells_charge (b : ℝ) : chargeInvariant (cells b) :=
  fun _ => conserved _ _ _ _

theorem fixed_temperature {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    ∃ β₀ ∈ Set.Icc (Polarized.hot (1/32)) 64,
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (s : ℕ → ℝ),
      Tendsto s atTop (𝓝 1) ∧ (∀ k, 0 < s k) ∧
      let g := rescale (cells b) φ hφ s
      chargeInvariant g ∧ exactMatch g β₀ ∧ ordered g β₀ := by
  let f := cells b
  let d := Polarized.hot (1/32)
  have ht (k : ℕ) :
      ∃ β ∈ Set.Icc d 64, gibbs (f.H k) (f.H k) β = expval (f.H k) (plusX (f.sites k)) ∧
        (1/8:ℝ)*(f.sites k:ℝ)^2 ≤ gibbs (f.H k) (planar (f.sites k)) β ∧
        gibbs (f.H k) ((jz (f.sites k))^2) β ≤
          Real.exp (1/4)/(2*Real.sqrt d)*(f.sites k:ℝ)*Real.sqrt (f.sites k)+ Real.exp (1/4)/4 := by
    obtain ⟨β,hβ,he,hp,hq,_⟩ := dimer_match (k+4) (by omega) hb hb'
    refine ⟨β,hβ,he,?_,hq.trans (le_of_eq ?_)⟩
    · dsimp only [f,cells]
      rw [one_div,inv_mul_eq_div]
      exact hp
    · dsimp only [d,f,cells]
      ring
  choose β hi he hp hq using ht
  obtain ⟨b₀,hb₀,φ,hφ,s,hs,hs',_,h⟩ := matched_subsequence f β
    (Polarized.hot_positive (by norm_num : (0:ℝ) ≤ 1/32)) (by norm_num : (0:ℝ)<1/8)
    hi (cells_charge b) he hp hq
  exact ⟨b₀,hb₀,φ,hφ,s,hs,hs',h⟩

/-- The obstruction allows unbounded waiting times, including times
depending arbitrarily on the sample. -/
theorem no_window (φ : ℕ → ℕ) (hφ : StrictMono φ) (s : ℕ → ℝ) (T : ℕ → ℝ) :
    ¬ gainWithin (rescale (cells 0) φ hφ s) T := by
  let g := rescale (cells 0) φ hφ s
  intro h
  obtain ⟨k,hn,t,_,hw⟩ := ((g.growing.eventually (eventually_ge_atTop (10^10))).and
    (h (1/10^24) (by norm_num))).exists
  have hw' : squeezeWitness (Protection.schrodinger
      ((s k:ℂ) • (cells 0).H (φ k)) t (plusX ((cells 0).sites (φ k)))) (1/10^24) := hw
  rw [EnergyScale.evolution] at hw'
  have floor (n : ℕ) (hn : 10^10 ≤ (cells 0).sites n) (t : ℝ) :
      ¬ squeezeWitness (Protection.schrodinger ((cells 0).H n) t
        (plusX ((cells 0).sites n))) (1/10^24) := by
    intro hs
    exact lt_irrefl _ (pure_floor (N:=64*(n+4)) hn
      (base_rotational (Dimers.left (n+4)) (Dimers.right (n+4))
        (Dimers.weight (n+4))) t hs)
  exact floor _ hn _ hw'

/-- Thermal easy-plane order at the exact polarized product energy does
not imply polarized-quench gain, even with arbitrarily long clocks. -/
theorem counterexample :
    ∃ (f : Family) (β : ℝ), 0 < β ∧ chargeInvariant f ∧
      exactMatch f β ∧ ordered f β ∧ ∀ T : ℕ → ℝ, ¬ gainWithin f T := by
  obtain ⟨β,hβ,φ,hφ,s,_,_,hz,he,ho⟩ := fixed_temperature (b:=0) le_rfl zero_le_one
  exact ⟨_,β,(Polarized.hot_positive (by norm_num : (0:ℝ) ≤ 1/32)).trans_le hβ.1,
    hz,he,ho,no_window φ hφ s⟩

end Squeezing.QuarticThermal
