module

public import Squeezing.GraphEnergyMeanLevel

@[expose] public section

/-!
# Macroscopic order on the full energy-preserving unitary orbit

The unitary and the observation time can both depend on the size.
The statement concerns the second moment of the order parameter.
Coherent polarization in a particular direction is a separate test.
-/

noncomputable section
namespace Squeezing.GraphEnergy.MeanField
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open Filter GraphDynamics
open scoped Topology

variable {n : ℕ → ℕ} {P : ∀ k, Mat (n k)} {r γ : ℕ → ℝ} {J Jz c β m : ℝ}
  {U : ∀ k, Op (n k)}

theorem eventually_uniform {α : ℕ → Type} [∀ k, Nonempty (α k)] (q : ∀ k, α k → Prop)
    (h : ∀ u : ∀ k, α k, ∀ᶠ k in atTop, q k (u k)) :
    ∀ᶠ k in atTop, ∀ a, q k a := by
  filter_upwards [h (fun k => Classical.epsilon fun a => ¬ q k a)] with k hk
  by_contra! hh
  exact Classical.epsilon_spec hh hk

namespace Diffuse
variable (g : Diffuse P c)
include g

theorem orbit_limits (hm : Phase (β*J/2) m) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J)
    (hr : Tendsto (fun k => |r k|) atTop (𝓝 (2*m)))
    (hu : ∀ᶠ k in atTop, U k ∈ unitary (Op (n k)))
    (he : ∀ᶠ k in atTop, Commute (U k) (xxz 0 J Jz (P k))) :
    let ρ := fun k => evolve (U k) (Mixed.state (n k) (r k) 0)
    Tendsto (fun k => mean (ρ k) (planar (n k))/(n k:ℝ)^2) atTop (𝓝 (m^2)) ∧
    Tendsto (fun k => mean (ρ k) ((jz (n k))^2)/(n k:ℝ)^2) atTop (𝓝 0) := by
  have h := g.optimal_orbit hm hβ.le hr hu he
  have hx : β*Jz/2 < β*J/2 := by linarith only [mul_lt_mul_of_pos_left hj hβ]
  exact ⟨h.planar_limit g hm hc (by positivity) hx,h.charge_limit g hm (by positivity) hx⟩

theorem matched_limits (hm : Phase (β*J/2) m) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J)
    (hr : Tendsto (fun k => |r k|) atTop (𝓝 (2*m)))
    (he : ∀ᶠ k in atTop, gibbs (xxz 0 J Jz (P k)) (xxz 0 J Jz (P k)) (γ k) =
      mean (Mixed.state (n k) (r k) 0) (xxz 0 J Jz (P k))) :
    let H := fun k => xxz 0 J Jz (P k)
    Tendsto (fun k => gibbs (H k) (planar (n k)) (γ k)/(n k:ℝ)^2) atTop (𝓝 (m^2)) ∧
    Tendsto (fun k => gibbs (H k) ((jz (n k))^2) (γ k)/(n k:ℝ)^2) atTop (𝓝 0) := by
  have h := g.optimal_matched hm hβ.le hr he
  have hx : β*Jz/2 < β*J/2 := by linarith only [mul_lt_mul_of_pos_left hj hβ]
  exact ⟨(h.planar_limit g hm hc (by positivity) hx).congr fun k => by
    rw [base_mean (ferro_symm _ _ _)],
    (h.charge_limit g hm (by positivity) hx).congr fun k => by
      rw [base_mean (ferro_symm _ _ _)]⟩

theorem uniform_orbit (hm : Phase (β*J/2) m) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J)
    (hr : Tendsto (fun k => |r k|) atTop (𝓝 (2*m))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ U ∈ unitary (Op (n k)), Commute U (xxz 0 J Jz (P k)) →
      let ρ := evolve U (Mixed.state (n k) (r k) 0)
      |mean ρ (planar (n k))/(n k:ℝ)^2 - m^2| < ε ∧
      |mean ρ ((jz (n k))^2)/(n k:ℝ)^2| < ε := by
  let T := fun k => {A : Op (n k) // A ∈ unitary (Op (n k)) ∧ Commute A (xxz 0 J Jz (P k))}
  have : ∀ k, Nonempty (T k) := fun _ => ⟨⟨1,one_mem _,Commute.one_left _⟩⟩
  have hh : ∀ᶠ k in atTop, ∀ A : T k,
      let ρ := evolve A.val (Mixed.state (n k) (r k) 0)
      |mean ρ (planar (n k))/(n k:ℝ)^2 - m^2| < ε ∧
      |mean ρ ((jz (n k))^2)/(n k:ℝ)^2| < ε := by
    apply eventually_uniform
    intro A
    obtain ⟨ha,hb⟩ := g.orbit_limits hm hc hβ hz hj hr
      (U:=fun k => (A k).val) (Eventually.of_forall fun k => (A k).property.1)
      (Eventually.of_forall fun k => (A k).property.2)
    filter_upwards [Metric.tendsto_nhds.mp ha ε hε,Metric.tendsto_nhds.mp hb ε hε]
      with k h₁ h₂
    rw [Real.dist_eq] at h₁ h₂
    rw [sub_zero] at h₂
    exact ⟨h₁,h₂⟩
  filter_upwards [hh] with k hk
  exact fun A hu he => hk ⟨A,hu,he⟩

theorem all_times (hm : Phase (β*J/2) m) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) (he : Matched P J Jz β r)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t : ℝ,
      let ρ := evolve (propagator (xxz 0 J Jz (P k)) t) (Mixed.state (n k) (r k) 0)
      |mean ρ (planar (n k))/(n k:ℝ)^2 - m^2| < ε ∧
      |mean ρ ((jz (n k))^2)/(n k:ℝ)^2| < ε := by
  filter_upwards [g.uniform_orbit hm hc hβ hz hj
    (g.matched_magnitude hm hβ hz hj he) hε] with k hk
  intro t
  exact hk _ (propagator_unitary (ferro_symm _ _ _) t) (propagator_commutes (Commute.refl _) t)

end Diffuse

end Squeezing.GraphEnergy.MeanField
