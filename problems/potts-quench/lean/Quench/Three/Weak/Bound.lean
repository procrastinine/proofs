module

public import Quench.Three.Weak.Control
public import Quench.Three.Spin.SpatialProfile

/-!
# Estimating the response to simultaneous changes in the source and detector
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

theorem projection_size (hv : FK.spinVariance f = 1) (g : Colour → ℝ) :
    |spinDot f g| ≤ 2 * ∑ a, |g a| := by
  rw [spinDot,abs_div]
  have h₁ : (1:ℝ) ≤ |q Colour| := by norm_num [q,Colour]
  refine (div_le_self (abs_nonneg _) h₁).trans ((abs_sum_le_sum_abs _ _).trans ?_)
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [abs_mul]
  have hh := RowSpectrum.unit_spin_bound hv a
  norm_num [q,Colour] at hh
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by nlinarith,by nlinarith⟩) (abs_nonneg _)

theorem field_projection (hv : FK.spinVariance f = 1) (g : Fin n → Colour → ℝ) :
    ∑ j, |spinDot f (g j)| ≤ 2 * fieldSize g := by
  rw [fieldSize,mul_sum]
  exact sum_le_sum fun j _ => projection_size hv _

/-- Pair the signed vector source with the point response. -/
def weakTarget (β T : ℝ) (f : Colour → ℝ) (g : Fin n → Colour → ℝ) :=
  (fieldLength β)⁻¹ * ∑ j, spinDot f (g j) * pointProfile x₀ (siteCoord (velocity ell*β) j,T)

theorem weakTarget_size (hv : FK.spinVariance f = 1) (hβ : 0 < β)
    (hg : fieldSize g ≤ K * fieldLength β) (T : ℝ) :
    |weakTarget β T f g| ≤ 2*K*pointProfile x₀ (0,0) := by
  have hp := point_pos (by norm_num : 0 < x₀) (by norm_num) (0,0)
  have hs := fieldLength_pos hβ
  rw [weakTarget,abs_mul,abs_of_pos (inv_pos.mpr hs),inv_mul_le_iff₀ hs]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ j, |spinDot f (g j)| * pointProfile x₀ (0,0)) ?_ ?_
  · refine sum_le_sum fun j _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (point_bound (by norm_num) (by norm_num) _ _) (abs_nonneg _)
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right ((field_projection hv _).trans
    (mul_le_mul_of_nonneg_left hg (by norm_num))) hp.le).trans_eq ?_
  ring

theorem weakTarget_error (hv : FK.spinVariance f = 1) (hβ : 0 < β)
    (hg : fieldSize g ≤ K * fieldLength β) (hε : 0 < ε) {T D : ℝ}
    (h : |fieldLength β * D -
      ∑ j, spinDot f (g j) * pointProfile x₀ (siteCoord (velocity ell*β) j,T)| ≤
        ε * ∑ j, |spinDot f (g j)|) :
    |D - weakTarget β T f g| ≤ ε * (2*K) := by
  have hs := fieldLength_pos hβ
  rw [← mul_le_mul_iff_right₀ hs,← abs_of_pos hs,← abs_mul,abs_of_pos hs,weakTarget,mul_sub,
    mul_inv_cancel_left₀ hs.ne']
  refine h.trans ((mul_le_mul_of_nonneg_left ((field_projection hv _).trans
    (mul_le_mul_of_nonneg_left hg (by norm_num))) hε.le).trans_eq ?_)
  ring

theorem weak_combine {a d c e p : ℝ} (hd : d ≠ 0)
    (h₁ : |a - b/c| ≤ ε) (h₂ : |b/d - e| ≤ ε*(2*K))
    (h₃ : |e| ≤ 2*K*p) (h₄ : |d/c| ≤ 2) (h₅ : |d/c-1| ≤ ε) :
    |a-e| ≤ ε*(1+4*K+2*K*p) := by
  have he : a-e = (a-b/c) + (b/d-e)*(d/c) + e*(d/c-1) := by
    rw [sub_mul,← mul_div_assoc,div_mul_cancel₀ _ hd]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  refine le_trans (b := ε+ε*(2*K)*2+2*K*p*ε) ?_ (by exact le_of_eq (by ring))
  refine add_le_add ((abs_add_le _ _).trans (add_le_add h₁ ?_)) ?_
  · rw [abs_mul]
    exact mul_le_mul h₂ h₄ (abs_nonneg _) ((abs_nonneg _).trans h₂)
  · exact mul_le_mul h₃ h₅ (abs_nonneg _) ((abs_nonneg _).trans h₃)

end Quench.Potts.Three.Magnetic
end
