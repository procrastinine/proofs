module

public import Quench.Three.Fusion.Chain

/-!
# An exponential coordinate at the end of the strip

For the entire row use the variable exp(iπt/3), which tends to zero
at large imaginary part. The drive only involves its cube.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Complex Inversion

def frequency : ℂ := Real.pi * I

def radial (t : ℂ) := exp ((frequency/3)*t)

def mode (t : ℂ) := exp (frequency*t)

def carrier (t : ℂ) := exp (θ t * I)

theorem carrier_ne (t : ℂ) : carrier t ≠ 0 := exp_ne_zero _

theorem radial_ne (t : ℂ) : radial t ≠ 0 := exp_ne_zero _

theorem mode_ne (t : ℂ) : mode t ≠ 0 := exp_ne_zero _

theorem carrier_add (s t : ℂ) : carrier (s+t) = carrier s * carrier t := by
  rw [carrier,carrier,carrier,← exp_add,θ,θ,θ,mul_add,add_mul]

theorem carrier_sub (s t : ℂ) : carrier (s-t) = carrier s * (carrier t)⁻¹ := by
  rw [carrier,carrier,carrier,θ,θ,θ,mul_sub,sub_mul,exp_sub,div_eq_mul_inv]

theorem carrier_sq (t : ℂ) : carrier t ^ 2 = radial t := by
  rw [carrier,radial,sq,← exp_add]
  congr 1
  simp only [θ,ell,frequency,Complex.ofReal_div,Complex.ofReal_ofNat]
  ring

theorem radial_cube (t : ℂ) : radial t ^ 3 = mode t := by
  rw [radial,mode,← exp_nat_mul,Nat.cast_ofNat]
  congr 1
  ring

theorem radial_norm (t : ℂ) : ‖radial t‖ = Real.exp (-(Real.pi/3)*t.im) := by
  rw [radial,norm_exp]
  congr 1
  rw [show frequency/3 * t = ((Real.pi/3 : ℝ) : ℂ)*(t*I) by
    simp only [frequency,Complex.ofReal_div,Complex.ofReal_ofNat]; ring]
  simp

theorem mode_norm (t : ℂ) : ‖mode t‖ = Real.exp (-Real.pi*t.im) := by
  rw [mode,frequency,norm_exp,mul_assoc]
  simp

theorem mode_lt {t : ℂ} (h : 0 < t.im) : ‖mode t‖ < 1 := by
  rw [mode_norm,Real.exp_lt_one_iff,neg_mul,neg_lt_zero]
  positivity

theorem mode_shift (t : ℂ) : mode (t+1/2) = I * mode t := by
  rw [mode,mode,mul_add,exp_add,mul_comm,frequency,
    show (Real.pi : ℂ)*I*(1/2)=Real.pi/2*I by ring,exp_pi_div_two_mul_I]

theorem mode_left (t : ℂ) : mode (t-1/2) = -(I * mode t) := by
  have he := mode_shift (t-1/2)
  rw [sub_add_cancel] at he
  rw [he,← mul_assoc,I_mul_I,neg_one_mul,neg_neg]

theorem radial_diff (t : ℂ) : HasDerivAt radial (radial t * (frequency/3)) t := by
  have hd := ((hasDerivAt_id' t).const_mul (frequency/3)).cexp
  rw [mul_one] at hd
  exact hd

theorem mode_diff (t : ℂ) : HasDerivAt mode (mode t * frequency) t := by
  have hd := ((hasDerivAt_id' t).const_mul frequency).cexp
  rw [mul_one] at hd
  exact hd

theorem radial_limit {ι : Type*} {l : Filter ι} {f : ι → ℂ}
    (h : Tendsto (fun i => (f i).im) l atTop) :
    Tendsto (fun i => radial (f i)) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [radial_norm,neg_mul]
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (h.const_mul_atTop (show (0:ℝ) < Real.pi/3 by positivity)))

theorem scale_mode (t : ℂ) : scale t = I * ((1-mode t)/(1+mode t)) := by
  rw [scale_tan,tan_exp,mode,frequency,
    show 2 * (Real.pi*t/2*I) = Real.pi*I*t by ring,mul_div_assoc]

theorem d_carrier (t : ℂ) : d t = (carrier t - carrier (-t))/I := by
  have ht : θ (-t) = -θ t := by simp [θ]
  rw [d,carrier,carrier,ht,exp_mul_I,exp_mul_I,cos_neg,sin_neg,eq_div_iff I_ne_zero]
  ring

theorem normW_radial (t : ℂ) : radial t * normW t = radial t ^ 2 + 1 := by
  have he : normW t = radial t + (radial t)⁻¹ := by
    rw [normW,radial,← exp_neg,
      show frequency/3*t = Real.pi*t/3*I by unfold frequency;ring,
      ← neg_mul,exp_mul_I,exp_mul_I,cos_neg,sin_neg]
    ring
  rw [he,mul_add,mul_inv_cancel₀ (radial_ne _),sq]

end Quench.Potts.Three.Spectral
end
