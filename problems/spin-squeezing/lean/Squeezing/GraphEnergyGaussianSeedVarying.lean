module

public import Squeezing.GraphEnergyGaussianSeedTransport

@[expose] public section

/-!
# Variable temperatures on easy-plane graphs

The microscopic estimates give both the static order and the early-time
displacement required for measured squeezing. Changing the temperature
leaves the half-turn symmetry intact.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

variable {n : ℕ → ℕ} {P : ∀ k, Mat (n k)} {b t : ℕ → ℝ} {J Jz m β c : ℝ}


theorem varying_order (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ k in atTop, Regular (P k) 0) (hg : ∀ᶠ k in atTop, Gap (P k) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hm : Phase (β*J/2) m) (h₀ : 0 < m)
    (hf : Tendsto (fun k => frob (P k) / Real.sqrt (n k)) atTop (𝓝 0))
    (hp : ∀ i, 0 < n i) (hb : Tendsto b atTop (𝓝 β)) :
    let s := spin P hn hp hβ hj h₀
    (reweight s b).Order ∧ Seed.Symmetric (reweight s b) ∧
      Seed.Unbiased (reweight s b) ∧ ThermalDisplacement s b := by
  let s := spin P hn hp hβ hj h₀
  have g := diffuse_of_frob hn hr hg hc hf
  have hu : 4 < β*J := by linarith only [hm.ordered_iff.mp h₀]
  have hq := ordered hn hr hg hc hz hj hβ hb hu hf
  have ho : s.Order := spin_order hn hr hg hc hz hj hβ hm h₀ hf hp
  refine ⟨reweight_order ho hb (radius_limit g hc hβ hz hj hm h₀ hb) ?_,?_,?_,?_⟩
  · rw [show (J-Jz)⁻¹ / β = 1/(β*(J-Jz)) by rw [one_div,mul_inv_rev,div_eq_mul_inv]]
    exact hq.second
  · exact fun i => (rescale_commute (reflection (P i) J Jz).symm (b i/β)).symm
  · refine hq.centered.congr fun i => ?_
    rw [div_eq_mul_inv,mul_comm]
    exact congrArg (fun x : ℝ => x*(Real.sqrt (n i))⁻¹)
      (reweight_gibbs s b i (jz (n i))).symm
  intro t ht hearly
  rw [show 1/(β*(J-Jz)⁻¹) = (J-Jz)/β by rw [one_div,mul_inv_rev,inv_inv,div_eq_mul_inv]]
  exact (early_rotations hn hr hg hc hz hj hβ hm h₀ hf hb ht hearly).2

def directed (J Jz : ℝ) (P : ∀ i, Mat (n i)) (hp : ∀ i, 0 < n i)
    (b : ℕ → ℝ) (i : ℕ) :=
  Velocity.Pointer.sample (xxz 0 J Jz (P i)) (hp i) (b i)

def centeredSample (J Jz : ℝ) (P : ∀ i, Mat (n i)) (hp : ∀ i, 0 < n i)
    (b : ℕ → ℝ) (i : ℕ) :=
  Seed.balanced (DiffuseSpin.reflect (n i)) (purified J Jz P hp b i)

theorem varying_squeezing (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ k in atTop, Regular (P k) 0) (hg : ∀ᶠ k in atTop, Gap (P k) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hm : Phase (β*J/2) m) (h₀ : 0 < m)
    (hf : Tendsto (fun k => frob (P k) / Real.sqrt (n k)) atTop (𝓝 0))
    (hp : ∀ i, 0 < n i) (hb : Tendsto b atTop (𝓝 β)) :
    let s := spin P hn hp hβ hj h₀
    Seed.Reference (reweight s b) (purified J Jz P hp b) ∧
      Seed.Centered (reweight s b) (centeredSample J Jz P hp b) ∧
      FullWindow s (purified J Jz P hp b) ∧
      FullWindow s (centeredSample J Jz P hp b) ∧
      FullWindow s (directed J Jz P hp b) ∧
      ∀ σ, Seed.Reference (reweight s b) σ → FullWindow s σ := by
  let s := spin P hn hp hβ hj h₀
  obtain ⟨ho,hs,_,hv⟩ := varying_order hn hr hg hc hz hj hβ hm h₀ hf hp hb
  have h₁ : Seed.oriented (reweight s b) = purified J Jz P hp b := by
    funext i
    exact (rescale_sample (s.f.H i) (hp i) hβ (b i)).1
  have h₂ : Seed.canonical (reweight s b) = centeredSample J Jz P hp b := by
    rw [Seed.canonical,h₁]
    rfl
  have h₃ : oriented (reweight s b) = directed J Jz P hp b := by
    funext i
    exact (rescale_sample (s.f.H i) (hp i) hβ (b i)).2
  dsimp only
  erw [←h₁,←h₂,←h₃]
  have hw := Seed.reference ho
  have hc' := Seed.canonical_centered ho hs
  exact ⟨hw,hc',reference_transport hb ho hv hw,reference_transport hb ho hv hc'.toReference,
    direct_transport hb ho hv,fun _ => reference_transport hb ho hv⟩


end Squeezing.GraphEnergy.Gaussian
