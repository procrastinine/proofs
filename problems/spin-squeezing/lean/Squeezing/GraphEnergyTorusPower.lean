module

public import Squeezing.GraphEnergyTorusDynamics

@[expose] public section

/-!
# A power law with no auxiliary exchange

There are L^d spins with L increasing through all integers starting
at two. The Hamiltonian contains only the physical XXZ interaction
with normalized inverse-distance couplings. In particular the case
of zero longitudinal coupling is the noncommuting XY ferromagnet.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Torus
open Finset

open ChainOperators GraphDynamics GraphCost OAT CubicTime Filter Conjecture
open scoped Topology

variable {d : ℕ} {p J Jz : ℝ}

def extra (d k : ℕ) := (k+2)^d - 2

theorem extra_count (hd : 0 < d) (k : ℕ) : extra d k+2 = (k+2)^d :=
  Nat.sub_add_cancel (count_two hd (by omega))

theorem extra_top (hd : 0 < d) : Tendsto (extra d) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro k
  have hh := Nat.le_self_pow hd.ne' (k+2)
  change k ≤ (k+2)^d-2
  omega

def label (hd : 0 < d) (k : ℕ) : Fin (extra d k+2) ≃ Point d (k+2) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,point_card,extra_count hd])

def power (hd : 0 < d) (p J Jz : ℝ) (k : ℕ) : Op (extra d k+2) :=
  xxz 0 J Jz (profile (label hd k) p)

theorem power_xy (hd : 0 < d) (p J : ℝ) (k : ℕ) :
    power hd p J 0 k = -(((J/2:ℝ):ℂ) •
      (component X (profile (label hd k) p) + component Y (profile (label hd k) p))) := by
  rw [power,transverse_component,zero_sub]

theorem power_symmetric (hd : 0 < d) (p J Jz : ℝ) (k : ℕ) :
    (power hd p J Jz k).toLinearMap.IsSymmetric := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
  let P := profile (label hd k) p
  let W := V (J • P) (J • P) (Jz • P)
  have hh : star W = W :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (V_symmetric _ _ _)
  change star (0-((1/2:ℝ):ℂ) • W) = 0-((1/2:ℝ):ℂ) • W
  rw [star_sub (0:Op (extra d k+2)) (((1/2:ℝ):ℂ) • W),star_zero,
    star_smul ((1/2:ℝ):ℂ) W,hh,Complex.star_def,Complex.conj_ofReal]

def series (hd : 0 < d) (p J Jz : ℝ) :=
  GraphCost.sample (extra_top hd) (power_symmetric hd p J Jz)

theorem series_count (hd : 0 < d) (p J Jz : ℝ) (k : ℕ) :
    (series hd p J Jz).sites k = (k+2)^d := extra_count hd k

theorem series_charge (hd : 0 < d) (p J Jz : ℝ) : chargeInvariant (series hd p J Jz) := by
  intro k
  change Commute (power hd p J Jz k) (jz (extra d k+2))
  rw [power,xxz]
  exact (Commute.zero_left _).sub_left
    (commute_scale (V_charge _ _).symm _).symm

theorem scalable (hd : 0 < d) (hp : 0 ≤ p) (h : p < 3*d/4) (hz : 0 ≤ Jz) (hJ : Jz < J) :
    ∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, squeezeWitness (Protection.schrodinger (power hd p J Jz k)
        (scale (extra d k)) (plusX (extra d k+2))) (q k) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  exact (Magnet.zero (extra_top hd) hd hp (by linarith) hz hJ).scalable (label hd) h

theorem xy_scalable (hd : 0 < d) (hp : 0 ≤ p) (h : p < 3*d/4) (hJ : 0 < J) :
    ∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, squeezeWitness (Protection.schrodinger (power hd p J 0 k)
        (scale (extra d k)) (plusX (extra d k+2))) (q k) :=
  scalable hd hp h le_rfl hJ

theorem cubic (hd : 0 < d) (hp : 0 ≤ p) (h : p ≤ 7*d/12) (hz : 0 ≤ Jz) (hJ : Jz < J) :
    cubicReadout (series hd p J Jz) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  obtain ⟨R,hs,hr⟩ := (Magnet.zero (extra_top hd) hd hp (by linarith) hz hJ).critical_protocol
    (label hd) h
  exact hs.cubic hr (power_symmetric hd p J Jz)

theorem minimum (hd : 0 < d) (hp : 0 ≤ p) (h : p < 7*d/12) (hz : 0 ≤ Jz) (hJ : Jz < J)
    {C : ℝ} (hc : 0 < C) :
    Tendsto (fun k => particles (extra d k)^(2/3:ℝ)*best
      (quench (power hd p J Jz k)) C) atTop (𝓝 ((3:ℝ)^(2/3:ℝ)/2)) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  exact (Magnet.zero (extra_top hd) hd hp (by linarith) hz hJ).minimum (label hd) h hc

end Squeezing.GraphEnergy.Torus
