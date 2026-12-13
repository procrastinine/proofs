module

public import Quench.Kubo.Mirror
public import Quench.Kubo.Field
public import Quench.Kubo.CosineGrid
public import Quench.Potts.Columns.Reflect

/-!
# From the mode experiment to the site experiment

Reflection in the detector makes the local readings even. The
derivative at a single chosen site is exactly the inverse cosine
transform of the derivatives of the sinusoidal preparations. At
zero age the same inversion returns the static time average.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n : ℕ} {p β t τ : ℝ} {f : C → ℝ}

local notation "X" => (Fin n → C)


open scoped Matrix.Norms.Operator

open Real
variable [NeZero n]

theorem mirror_released (β t : ℝ) (f : C → ℝ) (A : Matrix X X ℝ) :
    released β t f n (reindexAlgEquiv ℝ ℝ (mirror C n) A) = released β t f n A := by
  have h₁ : prepared β (reindexAlgEquiv ℝ ℝ (mirror C n) A) =
      reindexAlgEquiv ℝ ℝ (mirror C n) (prepared β A) := by
    rw [prepared,prepared,reindex_exp,map_smul,map_add,map_sub,map_smul,map_one,mirror_H]
  rw [released_eq,released_eq,h₁,reindex_trace,observe_apply,observe_apply]
  conv_rhs =>
    lhs
    arg 1
    rw [← reindex_trace (mirror C n)]
  rw [map_mul,map_mul,map_mul,mirror_evolve,mirror_evolve,reindex_complex,
    reindex_complex,mirror_site,neg_zero]

theorem localized_neg (β t : ℝ) (f g : C → ℝ) (j : Fin n) :
    localized β t f g n (-j).val = localized β t f g n j.val := by
  funext h
  rw [localized_eq,localized_eq,← mirror_site,← map_smul,mirror_released]

theorem response_sum (β t p : ℝ) (f : C → ℝ) :
    deriv (release β p t f n) 0 =
      ∑ j : Fin n, cos (p*j.val)*deriv (localized β t f f n j.val) 0 := by
  rw [← response_cos,source,map_sum]
  exact sum_congr rfl fun j _ => by
    rw [map_smul,smul_eq_mul,(localized_deriv β t f f j).deriv]

theorem site_inverse (β t : ℝ) (f : C → ℝ) (j : Fin n) :
    ∑ k : Fin n, cos (wave k*j.val) * deriv (release β (wave k) t f n) 0 =
      n * deriv (localized β t f f n j.val) 0 := by
  simp only [response_sum]
  exact wave_invert (fun i => deriv (localized β t f f n i.val) 0)
    (fun i => by rw [localized_neg]) j

theorem site_static (hβ : 0 ≤ β) (hf : ∑ i, f i = 0) (j : Fin n) :
    deriv (localized β 0 f f n j.val) 0 =
      β * (Spatial.timeMode (bulkEnergy C) β f 0 j.val n).re := by
  let g (i : Fin n) := (Spatial.timeMode (bulkEnergy C) β f 0 i.val n).re
  have he (i : Fin n) : g (-i) = g i := by
    by_cases hi : i = 0
    · simp [hi]
    have hp : 0 < i.val := Nat.pos_of_ne_zero fun h => hi (Fin.ext h)
    dsimp only [g]
    rw [Fin.val_neg,ite_eq_right hi,Spatial.mode_reflect hβ _ _ _ hp i.isLt]
  have hs (k : Fin n) : deriv (release β (wave k) 0 f n) 0 =
      β * (∑ i : Fin n, cos (wave k*i.val)*g i) := by
    have h := (derivative β hf (wave_allowed k) 0).deriv
    rw [mul_zero,zero_div,Thermal.cosine_zero,← Thermal.reading_zero,reading _ _ (wave_allowed k)] at h
    exact h
  apply mul_left_cancel₀ (by exact_mod_cast NeZero.ne n : (n:ℝ) ≠ 0)
  rw [← site_inverse]
  simp only [hs,mul_left_comm (cos _ ) β,← Finset.mul_sum,wave_invert g he]
  exact mul_left_comm _ _ _

end Quench.Potts.Kubo
end
