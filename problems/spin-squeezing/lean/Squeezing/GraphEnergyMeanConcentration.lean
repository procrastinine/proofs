module

public import Squeezing.GraphEnergyMeanLoss

@[expose] public section

/-!
# Persistent radial order without a time restriction

The squared deviation of the squared planar radius and the fourth
centered moment of the spin quantum number both vanish in density.
These bounds hold throughout the energy-preserving unitary orbit,
and for the actual Gibbs traces in either phase.
-/

noncomputable section
namespace Squeezing.GraphEnergy.MeanField
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open GraphDynamics Filter
open scoped Topology

variable {n : ℕ → ℕ} {P : ∀ k, Mat (n k)} {r : ℕ → ℝ} {J Jz β m c : ℝ}

namespace Diffuse
variable (g : Diffuse P c)
include g

theorem equilibrium_concentration (hm : Phase (β*J/2) m) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) :
    let H := fun k => xxz 0 J Jz (P k)
    Tendsto (fun k => gibbs (H k) ((radiusError (n k) m)^2) β/(n k:ℝ)^4) atTop (𝓝 0) ∧
    Tendsto (fun k => gibbs (H k) (((lossError (n k) m)^2)^2) β/(n k:ℝ)^4) atTop (𝓝 0) := by
  have h := g.equilibrium hm Jz
  have hx : β*Jz/2 < β*J/2 := by linarith only [mul_lt_mul_of_pos_left hj hβ]
  exact ⟨(h.radius_concentration g hm hc (by positivity) hx).congr fun k => by
    rw [base_mean (ferro_symm _ _ _)],
    (h.loss_concentration g hm hc (by positivity) hx).congr fun k => by
      rw [base_mean (ferro_symm _ _ _)]⟩

theorem uniform_concentration (hm : Phase (β*J/2) m) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J)
    (hr : Tendsto (fun k => |r k|) atTop (𝓝 (2*m))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ U ∈ unitary (Op (n k)), Commute U (xxz 0 J Jz (P k)) →
      let ρ := evolve U (Mixed.state (n k) (r k) 0)
      mean ρ ((radiusError (n k) m)^2)/(n k:ℝ)^4 < ε ∧
      mean ρ (((lossError (n k) m)^2)^2)/(n k:ℝ)^4 < ε := by
  let T := fun k => {A : Op (n k) // A ∈ unitary (Op (n k)) ∧ Commute A (xxz 0 J Jz (P k))}
  have : ∀ k, Nonempty (T k) := fun _ => ⟨⟨1,one_mem _,Commute.one_left _⟩⟩
  have hh : ∀ᶠ k in atTop, ∀ A : T k,
      let ρ := evolve A.val (Mixed.state (n k) (r k) 0)
      mean ρ ((radiusError (n k) m)^2)/(n k:ℝ)^4 < ε ∧
      mean ρ (((lossError (n k) m)^2)^2)/(n k:ℝ)^4 < ε := by
    apply eventually_uniform
    intro A
    have h := g.optimal_orbit hm hβ.le hr
      (U:=fun k => (A k).val) (Jz:=Jz) (Eventually.of_forall fun k => (A k).property.1)
      (Eventually.of_forall fun k => (A k).property.2)
    have hx : β*Jz/2 < β*J/2 := by linarith only [mul_lt_mul_of_pos_left hj hβ]
    exact ((h.radius_concentration g hm hc (by positivity) hx).eventually_lt_const hε).and
      ((h.loss_concentration g hm hc (by positivity) hx).eventually_lt_const hε)
  filter_upwards [hh] with k hk
  exact fun A hu he => hk ⟨A,hu,he⟩

theorem quench_concentration (hm : Phase (β*J/2) m) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) (he : Matched P J Jz β r)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t : ℝ,
      let ρ := evolve (propagator (xxz 0 J Jz (P k)) t) (Mixed.state (n k) (r k) 0)
      mean ρ ((radiusError (n k) m)^2)/(n k:ℝ)^4 < ε ∧
      mean ρ (((lossError (n k) m)^2)^2)/(n k:ℝ)^4 < ε := by
  filter_upwards [g.uniform_concentration hm hc hβ hz hj
    (g.matched_magnitude hm hβ hz hj he) hε] with k hk
  intro t
  exact hk _ (propagator_unitary (ferro_symm _ _ _) t) (propagator_commutes (Commute.refl _) t)

end Diffuse

end Squeezing.GraphEnergy.MeanField
