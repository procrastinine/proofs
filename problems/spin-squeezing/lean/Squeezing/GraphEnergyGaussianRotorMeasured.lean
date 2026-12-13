module

public import Squeezing.GraphEnergyGaussianRotorSpin
public import Squeezing.VelocityPointerDirect
public import Squeezing.VelocityPointerFloor

@[expose] public section

/-!
# Measured squeezing on nonuniform easy-plane graphs

A single measurement of the equilibrium sample and an outcome-dependent
rotation give an unconditional state independent of the observation time.
Its initial transverse variances are extensive. At every diverging time
small compared with the square root of volume the same preparation yields
a vanishing Wineland cost.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology
variable {n : ℕ → ℕ} {P : ∀ k, Mat (n k)} {b t : ℕ → ℝ} {J Jz m β c : ℝ}
variable {χ : ℝ}

theorem physical_window (s : Spin.System β χ m)
    (ht : Tendsto t atTop atTop)
    (he : Tendsto (fun i => t i / Real.sqrt (s.f.sites i)) atTop (𝓝 0)) :
    ∃ u, Window s.spacing u ∧ ∀ᶠ i in atTop, duration s u i = t i := by
  let u := fun i => if 0 < t i then (t i / Real.sqrt (s.f.sites i))/χ else 1
  have hp : ∀ i, 0 < u i := by
    intro i
    unfold u
    split
    · exact div_pos (div_pos (by assumption) (Real.sqrt_pos.mpr (s.volume _))) s.suscept
    exact zero_lt_one
  have hh := ht.eventually (eventually_gt_atTop 0)
  have h₁ := he.div_const χ
  rw [zero_div] at h₁
  have h₂ := ht.const_div_atTop χ
  have hχ := s.suscept
  refine ⟨u,⟨hp,h₁.congr' (hh.mono fun _ hi => (ite_eq_left hi).symm),h₂.congr' ?_⟩,?_⟩
  · filter_upwards [hh] with i hi
    have hr := Real.sqrt_pos.mpr (s.volume i)
    change χ/t i = (Real.sqrt (s.f.sites i))⁻¹ / u i
    rw [show u i = _ from ite_eq_left hi]
    field_simp
  filter_upwards [hh] with i hi
  have hr := Real.sqrt_pos.mpr (s.volume i)
  rw [duration_eq,show u i = _ from ite_eq_left hi]
  field_simp

theorem measured_window (s : Spin.System β χ m) (h : s.Order)
    (hs : ∀ u, Window s.spacing u →
      Tendsto (fun i => s.experiments.response i (u i)) atTop (𝓝 1))
    (ht : Tendsto t atTop atTop)
    (he : Tendsto (fun i => t i / Real.sqrt (s.f.sites i)) atTop (𝓝 0)) :
    Squeezes s t ∧ Tendsto (fun i => Ward.prepared (Velocity.Pointer.output s i (t i))
      ((s.spacing.step i:ℂ) • trial (s.f.sites i) (χ/(m*t i)))) atTop (𝓝 0) := by
  obtain ⟨u,hu,hd⟩ := physical_window s ht he
  obtain ⟨q,hq,hw⟩ := direct h hu (hs u hu)
  refine ⟨⟨q,hq,?_⟩,(output_regression h hu (hs u hu)).congr' ?_⟩
  · filter_upwards [hd,hw] with i hi hh
    rwa [←hi]
  filter_upwards [hd] with i hi
  rw [Velocity.Pointer.slope,hi]

theorem measured_squeezing (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ k in atTop, Regular (P k) 0) (hg : ∀ᶠ k in atTop, Gap (P k) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hm : Phase (β*J/2) m) (h₀ : 0 < m)
    (hf : Tendsto (fun k => frob (P k) / Real.sqrt (n k)) atTop (𝓝 0)) (hp : ∀ k, 0 < n k) :
    let s := spin P hn hp hβ hj h₀
    (∃ d > 0, ∀ᶠ i in atTop, ∀ q, Witness (oriented s i) q → d ≤ q) ∧
    ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
      Tendsto (fun i => t i/Real.sqrt (n i)) atTop (𝓝 0) →
      Squeezes s t ∧
      Tendsto (fun i => mean (Velocity.Pointer.output s i (t i)) (jx (n i))/n i)
        atTop (𝓝 m) ∧
      Tendsto (fun i => Ward.prepared (Velocity.Pointer.output s i (t i))
        ((step (n i):ℂ) • trial (n i) ((J-Jz)⁻¹/(m*t i)))) atTop (𝓝 0) := by
  let s := spin P hn hp hβ hj h₀
  have ho : s.Order := spin_order hn hr hg hc hz hj hβ hm h₀ hf hp
  obtain ⟨d,_,hd,_,hw⟩ := initial_bounds ho
  refine ⟨⟨d,hd,hw.mono fun _ hi => hi.1⟩,?_⟩
  intro t ht he
  have hs := (spin_rotation hn hr hg hc hz hj hβ hm h₀ hf hp).2.2
  have hh := measured_window s ho hs ht he
  exact ⟨hh.1,contrast ho he,hh.2⟩

end Squeezing.GraphEnergy.Gaussian
