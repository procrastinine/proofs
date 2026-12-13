module

public import Quench.Thermal.Corner.Growth
public import Quench.Thermal.Crossing.Reflection
public import Quench.Thermal.OffsetConverse

/-!
# The spin spectrum selected by torus rotation
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Thermal

open Complex Metric Set
open scoped Real
open Potts.HarmonicBox

variable {a b r d t B C : ℝ} {z : ℂ} {n : ℕ}

open MeasureTheory Quench.Tower

variable {τ : Measure Transfer} {o : Offsets} {F : ℕ → ℝ → ℂ → ℂ}

theorem TransferGrowth.scale (h : TransferGrowth τ b) (A : ℝ) (hA : 0 ≤ A) :
    TransferGrowth (ENNReal.ofReal A • τ) b := by
  obtain ⟨C,hC,hc⟩ := h.near
  refine ⟨fun s hs => (h.integrable s hs).smul_measure ENNReal.ofReal_ne_top,
    A*C,mul_nonneg hA hC,fun s hs hs' => ?_⟩
  rw [integral_smul_measure,ENNReal.toReal_ofReal hA,smul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc s hs hs') hA

theorem spatial_scale (A : ℝ) (ha : 0 ≤ A) (τ : Measure Transfer) (θ : ℝ) (z : ℂ) :
    spatial (ENNReal.ofReal A • τ) θ z = A * spatial τ θ z := by
  rw [spatial,spatial,integral_smul_measure,ENNReal.toReal_ofReal ha,real_smul]

namespace RotatedTraces

/-- The whole higher family vanishes and the remaining level masses
factor into a product of left and right coefficients. -/
theorem product (H : RotatedTraces F (spatial τ)) (ho : TwoOffsets τ o)
    (h : TransferGrowth τ b) (hb : b < 4*o.β) :
    ProductLaw o (levelMass τ o.α) (levelMass τ o.β) := by
  obtain ⟨u,hu,hg,hs⟩ := Corner.sparse H ho h hb
  exact hs.product hg hu (H.represents h) (H.front hg hu)

/-- The amplitude is the only remaining degree of freedom. It may be
zero if the field loses all its weight on the vacuum. -/
theorem selection (H : RotatedTraces F (spatial τ)) (ho : TwoOffsets τ o)
    (h : TransferGrowth τ b) (hb : b < 4*o.β) :
    ∃ A : ℝ, 0 ≤ A ∧ τ = ENNReal.ofReal A • exactTransfer (2*o.α) := by
  obtain ⟨A,hA,ha⟩ := h.offset_wave ho (H.product ho h hb)
  have hx := offset_range o
  refine ⟨A,hA,h.ext ((exactTransfer_growth hx.1 hx.2).scale A hA) ?_⟩
  intro θ hθ r hr
  have he := H.represents h θ hθ r hr
  change spatial τ θ r = ↑(spatial τ θ r).re at he
  rw [spatial_scale A hA,exactTransfer_spatial hx.1 hx.2 hr θ,← ofReal_mul,← ha r hr θ]
  exact he

theorem magnetic (H : RotatedTraces F (spatial τ)) (ho : TwoOffsets τ Tower.magnetic)
    (h : TransferGrowth τ b) (hb : b < 8/3) :
    ∃ A : ℝ, 0 ≤ A ∧ τ = ENNReal.ofReal A • exactTransfer (2/15) := by
  have h₁ : b < 4*Tower.magnetic.β := by unfold Tower.magnetic; dsimp; linarith
  simpa only [show 2*Tower.magnetic.α = 2/15 by norm_num [Tower.magnetic]]
    using H.selection ho h h₁

theorem pair (H : RotatedTraces F (spatial τ)) (ho : TwoOffsets τ o)
    (h : TransferGrowth τ b) (hb : b < 4*o.β) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ r : ℝ, 0 < r → ∀ θ : ℝ,
      spatial τ θ r = ↑(A * (2*(Real.cosh r - Real.cos θ))^(-(2*o.α))) := by
  obtain ⟨D,hD,hτ⟩ := H.selection ho h hb
  have hx := offset_range o
  refine ⟨D/intensity (2*o.α),div_nonneg hD (intensity_pos hx.1 hx.2).le,
    fun r hr θ => ?_⟩
  rw [hτ,spatial_scale D hD,exactTransfer_spatial hx.1 hx.2 hr θ,normalized,cylinder,
    ← ofReal_mul,div_mul_eq_mul_div,mul_div_assoc]

end RotatedTraces

end Quench.Thermal
end
