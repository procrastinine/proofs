module

public import Squeezing.GraphEnergyTorusGibbs
public import Squeezing.GraphEnergyMeanOrbit

@[expose] public section

/-!
# Exact product energies on every periodic torus

At any nonzero fixed polarization strictly below one, the finite-volume
energy match is unique and has an explicit ordered limiting temperature.
The matched Gibbs state and the entire time-dependent product orbit
have the same squared order in the thermodynamic limit.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Torus
open Finset

open ChainOperators GraphDynamics Conjecture GuardHilbert HybridGibbs Filter MeanField
open Mixed
open scoped Topology

variable {d : ℕ} {p J Jz s : ℝ}

theorem exact_mixed_matching (hd : 0 < d) (hp : 0 ≤ p) (hr : p < d)
    (hz : 0 ≤ Jz) (hJ : Jz < J) (hs : 0 < s) (hu : s < 1) :
    let H := power hd p J Jz
    let N := fun k => extra d k+2
    let γ := fun k => matchingBeta (profile (label hd k) p) J Jz s
    ordered (series hd p J Jz) (inverseTemp J s) ∧
    (∀ k, 0 < γ k ∧ ∀ b, (0 < b ∧ gibbs (H k) (H k) b =
      mean (Mixed.state (N k) s 0) (H k)) ↔ b = γ k) ∧
    Tendsto γ atTop (𝓝 (inverseTemp J s)) ∧
    Tendsto (fun k => gibbs (H k) (planar (N k)) (γ k)/(N k:ℝ)^2) atTop (𝓝 ((s/2)^2)) ∧
    Tendsto (fun k => gibbs (H k) ((jz (N k))^2) (γ k)/(N k:ℝ)^2) atTop (𝓝 0) ∧
    ∀ ε > 0, ∀ᶠ k in atTop, ∀ t : ℝ,
      let ρ := evolve (propagator (H k) t) (Mixed.state (N k) s 0)
      |mean ρ (planar (N k))/(N k:ℝ)^2 - (s/2)^2| < ε ∧
      |mean ρ ((jz (N k))^2)/(N k:ℝ)^2| < ε := by
  have f := diffuse (label hd) (extra_top hd) hd hp hr
  have h (k) := regular (label hd k) hd (side_two (label hd k)) hp hr
  have hj := hz.trans_lt hJ
  have hm := inverseTemp_phase hj hs hu
  have hb := inverseTemp_pos hj hs hu
  have ht : Tendsto (fun _ : ℕ => |s|) atTop (𝓝 (2*(s/2))) := by
    rw [show 2*(s/2)=s by ring,abs_of_pos hs]
    exact tendsto_const_nhds
  have hu' : |s| ≤ 1 := by rw [abs_of_pos hs]; exact hu.le
  have he := f.matched_limits hm (gap_pos hd hr) hb hz hJ (r:=fun _ => s) ht
    (γ:=fun k => matchingBeta (profile (label hd k) p) J Jz s)
    (Eventually.of_forall fun k => matchingBeta_energy (h k) (by omega) hj hJ hs.ne' hu')
  refine ⟨(ordered_iff hd hp hr hz hJ hb).mpr (inverseTemp_ordered hj hs hu),
    fun k => matchingBeta_spec (h k) (by omega) hj hJ hs.ne' hu',
    f.matching_limit hs hu hz hJ (r:=fun _ => s) (by rw [abs_of_pos hs]; exact tendsto_const_nhds),
    he.1,he.2,?_⟩
  intro ε hε
  filter_upwards [f.uniform_orbit hm (gap_pos hd hr) hb hz hJ (r:=fun _ => s) ht hε]
    with k hk
  intro t
  exact hk _ (propagator_unitary (ferro_symm _ _ _) t) (propagator_commutes (Commute.refl _) t)

end Squeezing.GraphEnergy.Torus
