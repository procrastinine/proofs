module

public import Quench.Three.Fusion.Centre

/-!
# The contribution of the propagating harmonic

In the exponential coordinate q, the leading logarithm of B has
the form A/q + Bq. A horizontal translation by a half multiplies q
by i. In the limiting flux a primitive consists of a linear term and
a logarithm of 1−q⁴, and the latter has identical endpoint values.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Complex Contour Inversion MeasureTheory

variable {z : ℂ}

def driveSlope (z : ℂ) := -4 * frequency * mode z / (1-mode z^2)

def waveFlux (A B z : ℂ) := 8 * (Real.pi : ℂ) * (A-B*mode z^4)/(1-mode z^4)

def wavePrimitive (A B z : ℂ) :=
  8 * (Real.pi : ℂ) * A * z + 2*I*(A-B)*log (1-mode z^4)

theorem upper_shift_half (h : 0 < z.im) : 0 < (z+1/2).im := by simpa

theorem mode_fourth_slit (h : 0 < z.im) : 1-mode z^4 ∈ slitPlane := by
  have ht : (mode z^4).re < 1 := (re_le_norm _).trans_lt (by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (mode_lt h) (by decide))
  exact Or.inl (by simpa using sub_pos.mpr ht)

theorem mode_fourth_ne (h : 0 < z.im) : 1-mode z^4 ≠ 0 :=
  slitPlane_ne_zero (mode_fourth_slit h)

theorem driveSlope_diff (h : 0 < z.im) : DifferentiableAt ℂ driveSlope z := by
  have hm := (mode_diff z).differentiableAt
  exact ((differentiableAt_const _).mul hm).div
    ((differentiableAt_const _).sub (hm.pow _)) (mode_sq_ne h)

theorem waveFlux_diff (A B : ℂ) (h : 0 < z.im) : DifferentiableAt ℂ (waveFlux A B) z := by
  have hm := (mode_diff z).differentiableAt.pow 4
  exact ((differentiableAt_const _).mul ((differentiableAt_const _).sub
    ((differentiableAt_const _).mul hm))).div ((differentiableAt_const _).sub hm) (mode_fourth_ne h)

theorem waveFlux_formula (A B : ℂ) (h : 0 < z.im) :
    (A/mode z + B*mode z) * driveSlope (z+1/2) -
      driveSlope z * (A/mode (z+1/2) + B*mode (z+1/2)) = waveFlux A B z := by
  have h₁ := mode_sq_ne h
  have h₂ := mode_sq_ne (upper_shift_half h)
  have h₃ := mode_ne z
  rw [mode_shift,mul_pow,I_sq,neg_one_mul,sub_neg_eq_add] at h₂
  rw [driveSlope,driveSlope,waveFlux,mode_shift,mul_pow,I_sq,neg_one_mul,sub_neg_eq_add,
    show 1-mode z^4 = (1-mode z^2)*(1+mode z^2) by ring,frequency]
  field_simp [I_ne_zero]
  ring_nf
  simp only [I_sq]
  ring

theorem wavePrimitive_deriv (A B : ℂ) (h : 0 < z.im) :
    HasDerivAt (wavePrimitive A B) (waveFlux A B z) z := by
  have hl := (((mode_diff z).pow 4).const_sub 1).clog (mode_fourth_slit h)
  have hd := ((hasDerivAt_id' z).const_mul (8*(Real.pi:ℂ)*A)).add
    (hl.const_mul (2*I*(A-B)))
  refine hd.congr_deriv ?_
  rw [waveFlux,frequency]
  simp only [Pi.pow_apply,Nat.cast_ofNat]
  field_simp [mode_fourth_ne h]
  ring_nf
  simp only [I_sq]
  ring

theorem waveFlux_continuous (A B : ℂ) :
    Continuous (fun x : ℝ => waveFlux A B (x+I)) :=
  continuous_iff_continuousAt.mpr fun x =>
    (waveFlux_diff A B (z := x+I) (by simp)).continuousAt.comp (f := fun x : ℝ => (x:ℂ)+I)
      (show ContinuousAt (fun x : ℝ => (x:ℂ)+I) x by fun_prop)

theorem waveFlux_integral (A B : ℂ) :
    across I (waveFlux A B) = 4*(Real.pi:ℂ)*A := by
  let G := fun x : ℝ => wavePrimitive A B (x+I)
  have hg (x : ℝ) : HasDerivAt G (waveFlux A B (x+I)) x := by
    have h := (wavePrimitive_deriv A B (z := x+I) (by simp)).comp (x:ℂ)
      ((hasDerivAt_id' (x:ℂ)).add_const I)
    rw [mul_one] at h
    exact h.comp_ofReal
  have he : across I (waveFlux A B) = G 0 - G (-(1/2)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hg x)
      ((waveFlux_continuous A B).intervalIntegrable _ _)
  rw [he]
  unfold G wavePrimitive
  push_cast
  rw [zero_add,show -(1/2:ℂ)+I = I-1/2 by ring,mode_left,(by decide : Even 4).neg_pow,
    mul_pow,show I^4 = 1 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,I_sq]; norm_num,one_mul]
  ring

end Quench.Potts.Three.Spectral
end
