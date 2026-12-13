module

public import Squeezing.GraphCostProtocol
public import Squeezing.GraphSpinAngleEdge

@[expose] public section

/-!
# Comparing the quench to a collective twist with a varying coupling

The shear is a times physical time divided by two. Both a and the
Hamiltonian may depend on the sample. An additive comparison error
is allowed at small times, while the slope must be small on the
scale of the first minimum.
-/

noncomputable section
namespace Squeezing.WeakAxis
namespace Minimum
open ChainOperators Conjecture Mixed MixedNoise OAT CubicTime PairNoise
  GraphCost Parity GraphSpin.Angle
open Velocity (translate translate_sub translate_smul)
open Filter
open scoped Topology InnerProductSpace

variable {n : ℕ → ℕ} {H : ∀ k, Op (n k+2)} {a δ t z : ℕ → ℝ}
  {κ c b : ℝ}


/-- Uniform action estimates for raising and lowering on the initial state. -/
structure Protocol (n : ℕ → ℕ) (H : ∀ k, Op (n k+2)) (a δ : ℕ → ℝ) : Prop where
  size : Tendsto n atTop atTop
  error : Tendsto δ atTop (𝓝 0)
  coupling : ∀ᶠ k in atTop, 0 < a k
  symmetric : ∀ᶠ k in atTop, (H k).toLinearMap.IsSymmetric
  charge : ∀ᶠ k in atTop, Commute (H k) (jz (n k+2))
  reflection : ∀ᶠ k in atTop, ∀ v, allX (n k+2) (H k v) = H k (allX (n k+2) v)
  action : ∀ᶠ k in atTop, ∀ t : ℝ, 0 ≤ t → ∀ T : Op (n k+2), ladder T →
    ‖(translate (H k) T t - translate (ideal (n k+2) (a k)) T t) (plusX (n k+2))‖ ≤
      δ k * Real.sqrt (particles (n k)) * (1 + (a k*t/2)/scale (n k))

namespace Protocol

theorem comp (p : Protocol n H a δ) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Protocol (n ∘ φ) (fun k => H (φ k)) (a ∘ φ) (δ ∘ φ) :=
  ⟨p.size.comp hφ,p.error.comp hφ,hφ.eventually p.coupling,hφ.eventually p.symmetric,
    hφ.eventually p.charge,hφ.eventually p.reflection,hφ.eventually p.action⟩

theorem nn (p : Protocol n H a δ) : ∀ᶠ k in atTop, 0 ≤ δ k := by
  filter_upwards [p.action] with k hk
  have he := (norm_nonneg _).trans (hk 0 le_rfl (ProductEnergy.raising (n k+2)) (Or.inl rfl))
  simp only [mul_zero,zero_div,add_zero,mul_one] at he
  exact nonneg_of_mul_nonneg_left he (Real.sqrt_pos.mpr (size_pos _))

end Protocol

end Minimum
end Squeezing.WeakAxis
