module

public import Quench.Potts.Rectangles.ObliqueTrace

/-!
# Logarithmic comparison at a fixed real tilt of the transfer
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n m : ℕ} {l : ℝ}
  {P : Bulk l} (D : Calibrated C P) (Ω : Vacuum (finRotate n) C) {z : ℂ}

variable {a b t u : ℝ}

open Spatial

variable {i j : ℕ}

variable (L : RowLine C (finRotate n)) (S : RowSpectrum C n) {w A : ℝ}

open Cubic Interpolation

def obliquePoint (w : ℝ) : ℂ := 1/2 + w*Complex.I

@[simp] theorem oblique_re (w : ℝ) : (obliquePoint w).re = 1/2 := by simp [obliquePoint]
@[simp] theorem oblique_im (w : ℝ) : (obliquePoint w).im = w := by simp [obliquePoint]

theorem oblique_neg (w : ℝ) : obliquePoint (-w) = star (obliquePoint w) := by
  apply Complex.ext <;> simp

theorem oblique_band (w : ℝ) : obliquePoint w ∈ band :=
  Pressure.centre_band_of_re (oblique_re w)

omit [Nonempty C] in
theorem oblique_phase (w : ℝ) :
    (-(L.rate P : ℂ)*stripSin (obliquePoint w) -
      ((L.momentum:ℂ)*Complex.I)*stripCos (obliquePoint w)).re = -L.tiltedRate P w := by
  have he : (π:ℂ)*obliquePoint w = π/2 + ((↑(π*w)):ℂ)*Complex.I := by
    rw [obliquePoint,Complex.ofReal_mul]
    ring
  rw [stripSin,stripCos,he,Complex.sin_add_mul_I,Complex.cos_add_mul_I,
    Complex.sin_pi_div_two,Complex.cos_pi_div_two,← Complex.ofReal_sinh,← Complex.ofReal_cosh]
  simp [RowLine.tiltedRate,-Complex.ofReal_mul,-Complex.ofReal_sinh,-Complex.ofReal_cosh]
  ring

include D in
theorem Calibrated.oblique_error (hn : 0 < n) {u : ℝ} (hu : 0 < u)
    (hu' : u ≤ radius |w|) (hs : L.small P ≤ 8*u) :
    0 < ‖L.bare P (obliquePoint w)‖^2 ∧
    |log (‖L.bare P (obliquePoint w)‖^2) + L.tiltedRate P w| ≤ bound |w| * u^3 := by
  have hh := height_ge hu hu'
  have hw : L.Window P (height u) :=
    ⟨hn,D.count,D.ang,D.acute,D.extend,by linarith [abs_nonneg w],
      (mul_le_mul_of_nonneg_right hs (exp_pos _).le).trans (scale hu)⟩
  obtain ⟨R⟩ := hw.log_row
  have hz : obliquePoint w ∈ RowLine.tube (height u) := by
    refine RowLine.middle_sub ⟨?_,?_,?_,?_⟩
    all_goals simp; linarith [(abs_le.mp le_rfl : -|w| ≤ w ∧ w ≤ |w|)]
  have hm : exp (R.g (obliquePoint w)).re = ‖L.bare P (obliquePoint w)‖^2 := by
    rw [← Complex.norm_exp,R.value _ hz,RowLine.twice,norm_mul,L.shift_norm,one_mul,norm_pow]
  have hd := (Complex.abs_re_le_norm _).trans (R.cubic (abs_nonneg w) hu hu'
    (compact_mem (oblique_band w) (by simp)))
  rw [Complex.sub_re,oblique_phase,sub_neg_eq_add] at hd
  rw [← hm,log_exp]
  exact ⟨exp_pos _,hd⟩

end Quench.Potts
end
