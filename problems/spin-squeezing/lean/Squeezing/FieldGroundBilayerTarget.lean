module

public import Squeezing.FieldGroundLayerLocal

@[expose] public section

/-!
# Two distinct selection laws for local bilayers

With fast horizontal mixing, weak vertical couplings and bounded
incident weight, the field range for a prescribed squeezing cost is
determined by that cost. The additional inverse-square-volume lower
bound on the field appears exactly when a fixed positive contrast is
required. For general layers, order can still be characterized by
the readout at a field proportional to the square of the target.
-/

noncomputable section
namespace Squeezing.FieldGround.Layers.Sequence
open Ward GuardHilbert TowerIdentity ChainOperators Exchange Conjecture Filter
open scoped InnerProductSpace Topology

variable (S : Sequence) {χ J : ℝ} {h p E : ℕ → ℝ}

def LocalBudget (J : ℝ) : Prop :=
  ∀ᶠ k in atTop, Budget (S.l k) (S.r k) (S.p k) (S.d k) (S.a k) (S.b k) J

def MixingLayers : Prop :=
  ∀ᶠ k in atTop, Mixing (S.l k) (S.r k) (S.p k) ∧
     4*(∑ i, |S.d k i|) + (∑ i, (S.a k i+S.b k i)) ≤ (S.count k:ℝ)/2

theorem uniform_local (hJ : 0 ≤ J) (hl : S.LocalBudget J) :
    UniformLocal S.family 2 J := by
  filter_upwards [hl] with k hk
  exact hk.interaction hJ

theorem local_extensive (hJ : 0 ≤ J) (hl : S.LocalBudget J) :
    Extensive S.family (4*(2+1)*J) := by
  filter_upwards [S.uniform_local hJ hl] with k hk
  have hx : Interaction (jx (S.family.sites k)) 1 1 := by
    rw [←show FieldRotation.spin (N:=S.family.sites k) 1 0 0 = jx (S.family.sites k) by
      apply ContinuousLinearMap.ext; intro x; simp [spin_components]]
    exact High.spin_interaction _ (by norm_num)
  simpa using! hx.double hk

/-- All horizontal graphs are allowed, including sequences with no
spectral expansion. -/
theorem local_breaking_iff (hb : S.AxialBudget χ) (hχ : 0 < χ)
    (hl : S.LocalBudget J) (hJ : 0 ≤ J) :
    Broken S.family ↔ Selectable S.family :=
  (S.response hb).order_iff_selectable hχ S.invariant (S.uniform_local hJ hl) (by decide)

theorem local_order_iff (hb : S.AxialBudget χ) (hχ : 0 < χ)
    (hl : S.LocalBudget J) (hJ : 0 ≤ J) (he : Edges S.family E)
    (hp : ∀ᶠ k in atTop, 1 ≤ S.family.sites k*p k) (ht : Tendsto p atTop (𝓝 0)) :
    OrderAt S.family E p ↔
      ∃ A : ℝ, 0 < A ∧ NoiseAt S.family (fun k => A*(p k)^2) p :=
  order_iff_noise_at_scale S.invariant he (S.local_extensive hJ hl)
    (by positivity) (S.response hb) hχ hp ht

theorem ordered (hm : S.MixingLayers) (hb : S.AxialBudget χ) :
    ∀ᶠ k in atTop, Ordered (S.l k) (S.r k) (S.p k) (S.d k) (S.a k) (S.b k) χ := by
  filter_upwards [hm,hb] with k hk hkb
  exact ⟨hk.1,S.planar k,S.axial k,hk.2,hkb⟩

theorem ground_order (hm : S.MixingLayers) : GroundOrder S.family (1/64) := by
  filter_upwards [hm] with k hk
  obtain ⟨E,v,g⟩ := ground_exists (symmetric (S.l k) (S.r k) (S.p k) (S.d k) (S.a k) (S.b k))
  exact ⟨E,hk.1.ground_order (S.planar k) (S.axial k) hk.2 g⟩

theorem mixing_extensive (hm : S.MixingLayers) (hb : S.AxialBudget χ) :
    Extensive S.family (5/4) := by
  filter_upwards [S.ordered hm hb] with k hk
  exact hk.extensive

theorem broken (hm : S.MixingLayers) (hb : S.AxialBudget χ) :
    Broken S.family := by
  refine ⟨1/80,by norm_num,?_⟩
  intro t ht
  have hu : Tendsto (fun k => (S.family.sites k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp S.family.growing
  filter_upwards [S.ordered hm hb,family_nonempty S.family,hu.eventually
    (eventually_ge_atTop (Real.sqrt (40/t)))] with k hk hn hnk
  intro e ψ g
  have h₁ : 1 ≤ t*(S.family.sites k:ℝ)^2/40 := by
    have h₂ := (Real.sqrt_le_iff.mp hnk).2
    rw [div_le_iff₀ ht] at h₂
    linarith only [h₂]
  have hx : contrast (S.family.sites k) t * S.family.sites k ≤ expval (jx _) ψ :=
    hk.magnetization g hn ht
  rwa [contrast,min_eq_left h₁] at hx

theorem mixing_cost_iff (hm : S.MixingLayers) (hb : S.AxialBudget χ) (hχ : 0 < χ)
    (hl : S.LocalBudget J) (hJ : 0 ≤ J) (hh : ∀ᶠ k in atTop, 0 < h k)
    (hp : ∀ᶠ k in atTop, 1 ≤ S.family.sites k*p k) (ht : Tendsto p atTop (𝓝 0)) :
    NoiseAt S.family h p ↔ Ceiling h p :=
  (S.ground_order hm).noise_iff (by norm_num) S.invariant (S.mixing_extensive hm hb)
    (by norm_num) (S.response hb) hχ (S.uniform_local hJ hl) (by decide) hh hp ht

theorem mixing_contrast_iff (hm : S.MixingLayers) (hb : S.AxialBudget χ) (hχ : 0 < χ)
    (hl : S.LocalBudget J) (hJ : 0 ≤ J) (hh : ∀ᶠ k in atTop, 0 < h k)
    (hp : ∀ᶠ k in atTop, 1 ≤ S.family.sites k*p k) (ht : Tendsto p atTop (𝓝 0)) :
    FieldTarget S.family h p ↔ ContrastRange S.family h p :=
  (S.ground_order hm).target_iff (by norm_num) S.invariant (S.mixing_extensive hm hb)
    (by norm_num) (S.response hb) hχ (S.uniform_local hJ hl) (by decide) hh hp ht

end Squeezing.FieldGround.Layers.Sequence
