module

public import Quench.Three.Weak.Line
public import Quench.Three.Weak.Profile
public import Quench.Response.Sampling

/-!
# Actual infinite-chain release after a continuous spin preparation
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Magnetic

open Kubo Matrix Spectral SpinTorus Real
open scoped Classical Matrix.Norms.Operator

variable {N n : ℕ} {β R M b K s : ℝ} {f : Colour → ℝ} {g : Fin n → Colour → ℝ}

local notation "X" => (Fin n → Colour)

open Thermal
local notation "x₀" => (2/15:ℝ)
variable {B U Z : ℕ → ℝ} {L : ℕ → ℕ} {T z ε : ℝ}

open Spatial.Arcs MeasureTheory
variable {G : ℕ → ℤ → Colour → ℝ} {F : ℕ → Colour → ℝ}

variable {A : ℝ} {H : ℝ → Colour → ℝ}

def latticeProfile (β : ℝ) (H : ℝ → Colour → ℝ) (j : ℤ) := H (j/fieldLength β)

theorem profile_summable (hβ : 0 < β) (hA : 0 ≤ A)
    (hH : ∀ x, ∑ a, |H x a| ≤ A * softWeight x) :
    Summable (siteSize (latticeProfile β H)) := by
  have hs := fieldLength_pos hβ
  refine (aliasMass_summable.mul_left (A * fieldLength β^2)).of_norm_bounded_eventually ?_
  filter_upwards [eventually_cofinite_ne 0] with j hj
  have hj' : (j:ℝ) ≠ 0 := by exact_mod_cast hj
  rw [Real.norm_of_nonneg (siteSize_nonneg _ _)]
  refine (hH (j/fieldLength β)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hA
  rw [softWeight,abs_div,abs_of_pos hs,inv_pow]
  calc
    _ ≤ ((|(j:ℝ)|/fieldLength β)^2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) _)
    _ = _ := by rw [div_pow,sq_abs,inv_div,div_eq_mul_inv]

theorem line_weak_profile (hf : ∑ a, f a = 0) (hv : FK.spinVariance f = 1)
    (hβ : Tendsto B atTop atTop)
    (hu : Tendsto U atTop (𝓝 T)) (hz : Tendsto Z atTop (𝓝 0))
    (hne : ∀ᶠ i in atTop, Z i ≠ 0)
    (hc : Continuous H) (hg : ∀ x, ∑ a, H x a = 0)
    (hA : 0 ≤ A) (hH : ∀ x, ∑ a, |H x a| ≤ A * softWeight x) :
    Tendsto (fun i => lineWeak (B i) (U i) f (latticeProfile (B i) H) (Z i) / Z i)
      atTop (𝓝 (∫ x, spinDot f (H x) * pointProfile x₀ (x,T))) := by
  refine infinite_from_rings (F := fun _ => f) hβ ?_ fun L hl => ?_
  · filter_upwards [hβ.eventually (eventually_gt_atTop 0)] with i hi
    exact profile_summable hi hA hH
  exact weak_profile_quench hf hv hβ hl hu hz hne hc hg hA hH

end Quench.Potts.Three.Magnetic
end
