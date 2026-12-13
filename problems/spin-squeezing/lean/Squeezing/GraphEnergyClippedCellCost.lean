module

public import Squeezing.GraphEnergyClippedInternalMass

@[expose] public section

/-!
# The full discrepancy scales with the number of cells

Both the energy bound and the sum of absolute spectral changes have a
coefficient independent of the number of spins in each cell.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset
open scoped ComplexConjugate

variable {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
open scoped Classical
variable {A : Mode Γ → ℝ} {E g μ : ℝ}
namespace Walk
variable (p : Walk Γ)
variable {Λ : Type} [Fintype Λ] [AddCommGroup Λ] {B : Mode (Γ × Λ) → ℝ}


theorem surplus_bound {M Y T : ℝ} (hm : 0 < M) (hy : 0 ≤ Y) (ht : 0 ≤ T)
    (hg : 0 < g) (hs : g ≤ 1/144) (he : E ≤ 288*g^2*T)
    (hb : Y^2 ≤ 36*E*(Y+M)) : Y ≤ 144*g*(T+M) := by
  have hv : 36*E*Y ≤ 72*g*T*Y := by
    linarith only [mul_le_mul_of_nonneg_right he hy,
      mul_le_mul_of_nonneg_right hs (show 0 ≤ g*T*Y by positivity)]
  have hw : 36*E*M ≤ 10368*g^2*T*M := by
    linarith only [mul_le_mul_of_nonneg_right he hm.le]
  by_contra! h
  have hz := mul_pos (sub_pos.mpr h) (show 0 < Y+72*g*(T+M) by positivity)
  linarith only [hz,hb,hv,hw,show 0 ≤ g*M*Y by positivity,
    show 0 ≤ g^2*T*M by positivity,sq_nonneg (g*T),sq_nonneg (g*M)]

theorem cell_discrepancy {b : ℝ} (hp : p.connected) (z : (p.cells Λ).Estimate B E)
    (hf : ∀ k : Mode Γ, ∀ l : Mode Λ, l ≠ 0 → B (productMode (k,l)) = b)
    (h0 : B 0 = 1/4) (ha : 1/4 ≤ (p.cells Λ).average B) (hg : 0 < g)
    (hs : g ≤ 1/144) (he : E ≤ 288*g^2*p.trace 0) :
    ∑ u, |B u-1/4| ≤ 492*g*(p.trace 0+volume Γ) := by
  have ht := p.trace_nonneg (le_rfl : (0:ℝ) ≤ 0)
  have hv := vol_pos Γ
  have hu : missingSum ((p.cells Λ).average B) (active B) ≤ 102*g*p.trace 0 := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [p.active_loss hp z,mul_le_mul_of_nonneg_right he ht,sq_nonneg (g*p.trace 0)]
  have hh := p.active_surplus z
  have hy : 0 ≤ p.surplus (active B) ((p.cells Λ).average B) :=
    sum_nonneg fun _ _ => mul_nonneg (p.rate_nonneg _) (le_max_right _ _)
  have hb := surplus_bound hv hy ht hg hs he hh
  linarith only [p.band_discrepancy z.toValid hf h0 ha,hu,hb,mul_nonneg hg.le hv.le]

end Walk


end Squeezing.GraphEnergy.Clipped
