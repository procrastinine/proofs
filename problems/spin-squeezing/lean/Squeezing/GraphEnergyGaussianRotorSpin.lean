module

public import Squeezing.GraphEnergyGaussianRotorLimits

@[expose] public section

/-!
# The equilibrium rotation of an easy-plane ferromagnet

The microscopic estimates apply to the ordinary raising spin divided
by the spontaneous moment, as well as to its cubic radial correction.
The physical response holds for every positive time small compared
with the square root of the volume. The spectral conclusions refer
to the same graph Hamiltonians and Gibbs ensembles.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology
variable {n : ℕ → ℕ} {P : ∀ k, Mat (n k)} {b t : ℕ → ℝ} {J Jz m β c : ℝ}

theorem early_rotations (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ k in atTop, Regular (P k) 0) (hg : ∀ᶠ k in atTop, Gap (P k) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hm : Phase (β*J/2) m) (h₀ : 0 < m)
    (hf : Tendsto (fun k => frob (P k) / Real.sqrt (n k)) atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 β)) (ht : ∀ᶠ k in atTop, 0 < t k)
    (hearly : Tendsto (fun k => t k/Real.sqrt (n k)) atTop (𝓝 0)) :
    let w := fun i => probe J Jz m (P i)
    Tendsto (fun i => (n i:ℝ)*(w i).travel (b i) (t i)/t i^2) atTop (𝓝 ((J-Jz)/β)) ∧
    Tendsto (fun i => (n i:ℝ)*(w i).corrected.travel (b i) (t i)/t i^2)
      atTop (𝓝 ((J-Jz)/β)) := by
  have g := diffuse_of_frob hn hr hg hc hf
  have hu : 4 < β*J := by linarith only [hm.ordered_iff.mp h₀]
  have hq := (ordered hn hr hg hc hz hj hβ hb hu hf).second
  have he := drift_limits g hc hβ hz hj h₀ hb hf
  exact ⟨physical_response (W:=fun i => probe J Jz m (P i)) hn hβ (sub_pos.mpr hj)
      hb (raw_local g h₀ J Jz) (radius_limit g hc hβ hz hj hm h₀ hb) hq he.1 ht hearly,
    physical_response (W:=fun i => (probe J Jz m (P i)).corrected) hn hβ (sub_pos.mpr hj)
      hb (corrected_local g h₀ J Jz) (corrected_radius g hc hβ hz hj hm h₀ hb)
      hq he.2 ht hearly⟩

def spin (P : ∀ k, Mat (n k)) (hn : Tendsto n atTop atTop) (hp : ∀ k, 0 < n k)
    (hβ : 0 < β) (hj : Jz < J) (h₀ : 0 < m) : Spin.System β (J-Jz)⁻¹ m where
  f := ⟨n,hn,fun k => xxz 0 J Jz (P k),fun k => ferro_symm J Jz (P k)⟩
  sites := hp
  axial k := conserved J Jz (P k)
  temp := hβ
  suscept := inv_pos.mpr (sub_pos.mpr hj)
  signal := h₀

theorem spin_order (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ k in atTop, Regular (P k) 0) (hg : ∀ᶠ k in atTop, Gap (P k) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hm : Phase (β*J/2) m) (h₀ : 0 < m)
    (hf : Tendsto (fun k => frob (P k) / Real.sqrt (n k)) atTop (𝓝 0))
    (hp : ∀ k, 0 < n k) :
    (spin P hn hp hβ hj h₀).Order := by
  have g := diffuse_of_frob hn hr hg hc hf
  have hu : 4 < β*J := by linarith only [hm.ordered_iff.mp h₀]
  have hq := (ordered hn hr hg hc hz hj hβ tendsto_const_nhds hu hf).second.const_mul β
  rw [show β*(1/(β*(J-Jz))) = (J-Jz)⁻¹ by field_simp] at hq
  exact ⟨⟨2,interactionCost J Jz,by unfold interactionCost;positivity,
      hr.mono fun _ hi => expansion hi _ _⟩,
    radius_limit g hc hβ hz hj hm h₀ tendsto_const_nhds,
    hq.congr fun _ => (mul_div_assoc _ _ _).symm⟩

theorem spin_rotation (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ k in atTop, Regular (P k) 0) (hg : ∀ᶠ k in atTop, Gap (P k) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hm : Phase (β*J/2) m) (h₀ : 0 < m)
    (hf : Tendsto (fun k => frob (P k) / Real.sqrt (n k)) atTop (𝓝 0))
    (hp : ∀ k, 0 < n k) :
    let s := spin P hn hp hβ hj h₀
    (∀ u, s.Passes u) ∧
      (∀ F, Tendsto (fun i => (s.experiments.spectrum F i).law.joint)
        atTop (𝓝 (jointNormal (β/(J-Jz)⁻¹)))) ∧
      ∀ u, Window s.spacing u →
        Tendsto (fun i => s.experiments.response i (u i)) atTop (𝓝 1) := by
  let s := spin P hn hp hβ hj h₀
  let F := fun i => (s.experiments.m i).frame
  have g := diffuse_of_frob hn hr hg hc hf
  have ho : s.Order := spin_order hn hr hg hc hz hj hβ hm h₀ hf hp
  have h := s.experiments.ordered (s.static ho) F
  have he := (drift_limits g hc hβ hz hj h₀ tendsto_const_nhds hf).2
  have hd : ∀ᶠ i in atTop, s.spacing.step i^2 = (s.f.sites i:ℝ)⁻¹ :=
    Eventually.of_forall fun _ => step_sq _
  have hC : ∀ᶠ i in atTop, ‖(s.experiments.m i).A‖ ≤ Spin.correctedBudget m⁻¹ :=
    (corrected_local g h₀ J Jz).mono fun _ hi => Expansion.norm hi.1
  have hm' : Tendsto (fun i => (s.experiments.spectrum F i).law.mismatch) atTop (𝓝 0) :=
    mismatch_limit F s.experiments.ratio (fun _ => hβ) tendsto_const_nhds hd (a:=J-Jz)
      (div_inv_eq_mul _ _) hC h he
  have htwo := (s.line_two ho F).mp (line_of_mismatch hm')
  refine ⟨(s.two_all ho).mp htwo,fun b => (s.two_joint ho b).mp htwo,?_⟩
  intro u hu
  change Tendsto (fun i => s.experiments.response i (u i)) _ _
  rw [s.experiments.response_eq F hu]
  exact h.power_of_mismatch hm' (le_add_of_nonneg_right (sq_nonneg (Spin.correctedBudget m⁻¹)))
    (hC.mono fun i hi => row_bound (F i) hβ s.experiments.ratio (s.spacing.pos i) hi)
    hu.small (Eventually.of_forall fun i => (hu.pos i).le)

end Squeezing.GraphEnergy.Gaussian
