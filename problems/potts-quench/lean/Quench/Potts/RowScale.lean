module

public import Quench.Potts.RowCalibration

/-!
# The height and constants for a cubic approximation
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

namespace Cubic

open Real Interpolation

/-- Maximum joint scale of the inverse size and the low-energy condition
at fixed imaginary height B. -/
def radius (B : ℝ) := 1 / (512 * exp (π*(B+21)))

def height (m : ℝ) := log (1/(512*m)) / π

def bound (B : ℝ) := 160120*150000*exp (π*(B+1))^4 * (512*exp π)^3

theorem radius_pos (B : ℝ) : 0 < radius B := by unfold radius; positivity
theorem bound_pos (B : ℝ) : 0 < bound B := by unfold bound; positivity

variable {m B : ℝ}

theorem height_ge (hm : 0 < m) (h : m ≤ radius B) : B+21 ≤ height m := by
  unfold radius at h
  rw [le_div_iff₀ (by positivity)] at h
  rw [height,le_div_iff₀ pi_pos,← exp_le_exp,exp_log (by positivity),mul_comm,
    le_div_iff₀ (by positivity)]
  linarith

theorem exp_height (hm : 0 < m) : exp (π*height m) = 1/(512*m) := by
  rw [height,mul_div_cancel₀ _ pi_pos.ne',exp_log (by positivity)]

theorem scale (hm : 0 < m) : 8*m*exp (π*height m) ≤ 1/64 := by
  rw [exp_height hm]
  exact le_of_eq (by field_simp;ring)

theorem constant (B : ℝ) (hm : 0 < m) :
    160120*150000*exp (π*(B+1))^4 / exp (π*(height m - 1))^3 = bound B * m^3 := by
  rw [mul_sub,mul_one,exp_sub,exp_height hm]
  unfold bound
  field_simp

theorem compact_mem {z : ℂ} (hz : z ∈ band) (hi : |z.im| ≤ B) :
    z ∈ compact (B+1) :=
  ⟨by linarith [hz.1],by linarith [hz.2],by linarith⟩

theorem centre_mem (hb : 0 ≤ B) : (1/2:ℂ) ∈ compact (B+1) :=
  compact_mem centre_band (by simpa)

end Cubic

namespace RowLine.LogRow

open Cubic Interpolation

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n : ℕ} {l m B : ℝ}
  {L : RowLine C (finRotate n)} {P : Bulk l} (R : L.LogRow P (height m))

theorem cubic (hb : 0 ≤ B) (hm : 0 < m) (hr : m ≤ radius B)
    {z : ℂ} (hz : z ∈ compact (B+1)) :
    ‖R.g z - (-(L.rate P : ℂ)*stripSin z - ((L.momentum:ℂ)*Complex.I)*stripCos z)‖ ≤
      bound B * m^3 := by
  have hh := height_ge hm hr
  rw [← constant B hm]
  exact R.phase (by linarith) (by linarith) (by linarith) (by linarith) hz

end RowLine.LogRow

end Quench.Potts
end
