module

public import Quench.Three.Spin.MomentAxis
public import Quench.Three.Response.Limit

/-!
# Calibrating a weak preparation by the uniform line susceptibility
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Magnetic

open Kubo Matrix Spectral SpinTorus Real
open scoped Classical Matrix.Norms.Operator

variable {N n : ℕ} {β R M b K s : ℝ} {f : Colour → ℝ} {g : Fin n → Colour → ℝ}

local notation "X" => (Fin n → Colour)

/-- Number of lattice sites per unit of scaled distance. -/
def fieldLength (β : ℝ) := velocity ell * β / (2*π)

/-- Spin normalization determined by an independent static measurement. -/
def fieldAmplitude (β : ℝ) :=
  √(susceptibility β standard / (fieldLength β * (β/(2*π))))

def fieldCoupling (β : ℝ) := (fieldLength β * (β/(2*π)) * fieldAmplitude β)⁻¹

theorem fieldLength_pos (hβ : 0 < β) : 0 < fieldLength β :=
  div_pos (mul_pos speed_pos hβ) (by positivity)

theorem fieldLength_le (hβ : 0 < β) (hc : |velocity ell * β - N| ≤ 1) (hn : 0 < N) :
    fieldLength β ≤ N := by
  rw [fieldLength,div_le_iff₀ (by positivity)]
  have h₁ : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hp := mul_pos speed_pos hβ
  nlinarith [(abs_le.mp hc).2,two_le_pi]

theorem fieldAmplitude_identity (hβ : 0 < β) (hs : 0 < susceptibility β standard) :
    0 < fieldAmplitude β ∧ (fieldAmplitude β)⁻¹ * fieldCoupling β =
      (susceptibility β standard)⁻¹ := by
  have hl := fieldLength_pos hβ
  have hb : 0 < fieldAmplitude β := sqrt_pos.mpr (by positivity)
  refine ⟨hb,?_⟩
  rw [fieldCoupling,← mul_inv]
  congr 1
  rw [mul_left_comm,← sq,fieldAmplitude,sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]

variable {B : ℕ → ℝ}

theorem field_scale (hβ : Tendsto B atTop atTop) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ i in atTop, 0 < susceptibility (B i) standard ∧
      d * squareAmplitude (thermalRing (B i)) ≤ fieldAmplitude (B i) := by
  obtain ⟨c,hc,h⟩ := magnetic_lower standard_centred standard_unit
  have hp := calibration_pos
  have hh := susceptibility_limit standard_centred standard_unit hβ
  have hn := ring_length hβ
  refine ⟨√(c*calibration/2),by positivity,?_⟩
  filter_upwards [hn.eventually h,hn.eventually mass_eq_doublet,ring_close hβ,
    hβ.eventually (eventually_gt_atTop 0),
    scale_pos standard_centred standard_unit hβ,
    hh.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))]
    with i h₁ h₂ h₃ hi ha h₄
  have hχ := (lt_div_iff₀ ha).mp h₄
  have hχ' := (show 0 < 1/2 * susceptibilityScale (B i) standard by positivity).trans hχ
  refine ⟨hχ',?_⟩
  let N := thermalRing (B i)
  have hn' := NeZero.pos N
  have hm : 0 < meanSpin normalization standard N :=
    full_positive standard_centred standard_unit _ hn'
  have h₅ := h₁ _ (reference_orthonormal (B i))
  rw [h₂] at h₅
  have hl := fieldLength_pos hi
  have ht : B i/(2*π) ≤ B i := div_le_self hi.le (by linarith [two_le_pi])
  rw [squareAmplitude,← sqrt_mul (by positivity),fieldAmplitude]
  refine sqrt_le_sqrt ((le_div_iff₀ (by positivity)).mpr ?_)
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (fieldLength_le hi h₃ hn') ht (by positivity) (by positivity))
    (by positivity)) ?_
  refine le_trans ?_ hχ.le
  rw [susceptibilityScale,units]
  linarith only [mul_le_mul_of_nonneg_left h₅
    (show 0 ≤ B i * (N:ℝ) * calibration by positivity)]

end Quench.Potts.Three.Magnetic
end
