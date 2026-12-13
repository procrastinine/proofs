module

public import Squeezing.GraphEnergyGaussianSeedVarying
public import Squeezing.GraphEnergyMeanCrossing

@[expose] public section

/-!
# Orientation at exactly matched energy

For product polarizations with limiting magnitude strictly between zero
and one, the energy selects an ordered Gibbs state. Orienting a purifying
copy preserves that energy exactly, as does the optional half turn.
These are distinct preparations from the product state itself.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

variable {n : ℕ → ℕ} {P : ∀ k, Mat (n k)} {b t : ℕ → ℝ} {J Jz m β c : ℝ}


variable {p : ℝ} {r : ℕ → ℝ}

theorem matched_energy {N : ℕ} {A : Mat N} (h : Regular A 0) (hn : 0 < N)
    (hz : 0 ≤ Jz) (hj : Jz < J) (h₀ : p ≠ 0) (h₁ : |p| ≤ 1) :
    let H := xxz 0 J Jz A
    let σ := Seed.spinSample H hn (matchingBeta A J Jz p)
    mean σ H = mean (Mixed.state N p 0) H ∧
      mean (Seed.balanced (DiffuseSpin.reflect N) σ) H = mean (Mixed.state N p 0) H := by
  dsimp only
  rw [(Seed.HalfTurn.physical N).even _ (reflection _ _ _),
    Seed.spin_fixed (ferro_symm _ _ _) hn _ (conserved _ _ _).symm,
    matchingBeta_energy h hn (hz.trans_lt hj) hj h₀ h₁]
  exact ⟨rfl,rfl⟩

theorem matched_squeezing (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ k in atTop, Regular (P k) 0) (hg : ∀ᶠ k in atTop, Gap (P k) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J)
    (hf : Tendsto (fun k => frob (P k) / Real.sqrt (n k)) atTop (𝓝 0))
    (hp : ∀ i, 0 < n i) (h₀ : 0 < p) (h₁ : p < 1)
    (ha : Tendsto (fun i => |r i|) atTop (𝓝 p)) :
    let s := spin P hn hp (inverseTemp_pos (hz.trans_lt hj) h₀ h₁) hj (half_pos h₀)
    let b := fun i => matchingBeta (P i) J Jz (r i)
    let σ := purified J Jz P hp b
    let ρ := centeredSample J Jz P hp b
    Tendsto b atTop (𝓝 (inverseTemp J p)) ∧
      (∀ᶠ i in atTop, let H := xxz 0 J Jz (P i)
        mean (σ i) H = mean (Mixed.state (n i) (r i) 0) H ∧
          mean (ρ i) H = mean (Mixed.state (n i) (r i) 0) H) ∧
      FullWindow s σ ∧ FullWindow s ρ ∧ FullWindow s (directed J Jz P hp b) := by
  have hb := (diffuse_of_frob hn hr hg hc hf).matching_limit h₀ h₁ hz hj ha
  obtain ⟨_,_,hσ,hρ,hd,_⟩ := varying_squeezing hn hr hg hc hz hj
    (inverseTemp_pos (hz.trans_lt hj) h₀ h₁)
    (inverseTemp_phase (hz.trans_lt hj) h₀ h₁) (half_pos h₀) hf hp hb
  refine ⟨hb,?_,hσ,hρ,hd⟩
  filter_upwards [hr,ha.eventually_const_lt h₀,ha.eventually_lt_const h₁] with i hi h0 h1
  exact matched_energy hi (hp i) hz hj (abs_pos.mp h0) h1.le


end Squeezing.GraphEnergy.Gaussian
