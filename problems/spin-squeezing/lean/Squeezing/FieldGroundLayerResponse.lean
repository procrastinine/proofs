module

public import Squeezing.FieldGroundBilayer

@[expose] public section

/-!
# Field selection on growing disordered bilayers

The geometry of the horizontal graph and all bond strengths can vary
with size. In particular, the assumptions do not specify an ordered
multiplet of a rotational reference operator.
-/

noncomputable section
namespace Squeezing.FieldGround.Layers
open Ward GuardHilbert TowerIdentity ChainOperators Exchange Conjecture Filter
open scoped InnerProductSpace Topology

structure Sequence where
  count : ℕ → ℕ
  growing : Tendsto count atTop atTop
  edges : ℕ → ℕ
  l : ∀ k, Fin (edges k) → Fin (count k)
  r : ∀ k, Fin (edges k) → Fin (count k)
  p : ∀ k, Fin (edges k) → ℝ
  d : ∀ k, Fin (edges k) → ℝ
  a : ∀ k, Fin (count k) → ℝ
  b : ∀ k, Fin (count k) → ℝ
  planar : ∀ k i, 0 ≤ a k i
  axial : ∀ k i, 0 < b k i

namespace Sequence

variable (S : Sequence) {D χ : ℝ} {E p : ℕ → ℝ}

def family : Family where
  sites k := S.count k+S.count k
  growing := S.growing.atTop_add_atTop S.growing
  H k := model (S.l k) (S.r k) (S.p k) (S.d k) (S.a k) (S.b k)
  hermitian _ := symmetric _ _ _ _ _ _

theorem invariant : chargeInvariant S.family := fun _ => conserved _ _ _ _ _ _

def AxialBudget (χ : ℝ) : Prop :=
  ∀ᶠ k in atTop, ∑ i, 1/S.b k i ≤ χ*S.family.sites k

def AnisotropyBudget (D : ℝ) : Prop :=
  ∀ᶠ k in atTop, 2*(∑ i, |S.p k i+S.d k i|) + ∑ i, |S.a k i+S.b k i| ≤ D*S.family.sites k

theorem response (hb : S.AxialBudget χ) : UniformResponse S.family χ := by
  filter_upwards [hb] with k hk
  exact axial_control _ _ _ _ (S.planar k) (S.axial k) hk

theorem locality (hd : S.AnisotropyBudget D) : Extensive S.family D := by
  filter_upwards [hd] with k hk
  exact (extensive _ _ _ _ _ _).trans hk

theorem breaking_iff (hb : S.AxialBudget χ) :
    Broken S.family ↔ WeaklySelectable S.family :=
  (S.response hb).order_iff_weaklySelectable S.invariant

theorem density_iff (hb : S.AxialBudget χ) (hd : S.AnisotropyBudget D)
    (he : Edges S.family E) :
    DensityOrder S.family E ↔ WeaklySelectable S.family :=
  (S.response hb).order_iff_density S.invariant he (S.locality hd)

theorem heisenberg_iff (hb : S.AxialBudget χ) (hχ : 0 < χ) (hd : S.AnisotropyBudget D)
    (he : Edges S.family E) :
    LowEnergyOrder S.family E ↔ FieldSqueezing S.family :=
  (S.response hb).order_iff_heisenberg hχ S.invariant he (S.locality hd)

theorem target_iff (hb : S.AxialBudget χ) (hχ : 0 < χ)
    (hd : S.AnisotropyBudget D) (hD : 0 ≤ D) (he : Edges S.family E)
    (hp : ∀ᶠ k in atTop, 1 ≤ S.family.sites k*p k) (ht : Tendsto p atTop (𝓝 0)) :
    OrderAt S.family E p ↔ BoundedTarget S.family p :=
  response_order_iff_target S.invariant he (S.locality hd) hD (S.response hb) hχ hp ht

end Sequence
end Squeezing.FieldGround.Layers
