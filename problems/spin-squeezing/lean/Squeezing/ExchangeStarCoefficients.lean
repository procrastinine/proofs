module

public import Squeezing.ExchangeStar

@[expose] public section

/-!
# Coherent coefficients at the return times

The three odd Taylor coefficients of the phase are proportional to
the number of completed periods. The sine readout supplies an extra
cubic term. Its derivative controls the splitting of a cubic
cancellation under detuning.
-/

noncomputable section
namespace Squeezing.ExchangeStar

@[fun_prop] theorem B₁_continuous : Continuous B₁ := by unfold B₁; fun_prop

@[fun_prop] theorem B₃_continuous : Continuous B₃ := by unfold B₃; fun_prop

@[fun_prop] theorem B₅_continuous : Continuous B₅ := by unfold B₅; fun_prop

@[fun_prop] theorem c_continuous (a ρ g : ℝ) : Continuous (c a ρ g) := by unfold c; fun_prop

@[fun_prop] theorem d_continuous (a ρ g : ℝ) : Continuous (d a ρ g) := by unfold d; fun_prop

@[fun_prop] theorem e_continuous (a ρ g : ℝ) : Continuous (e a ρ g) := by unfold e; fun_prop

@[fun_prop] theorem cubic_continuous (a ρ g : ℝ) : Continuous (cubic a ρ g) := by
  unfold cubic
  fun_prop

@[fun_prop] theorem quintic_continuous (a ρ g : ℝ) : Continuous (quintic a ρ g) := by
  unfold quintic
  fun_prop

theorem sin_int (k : ℤ) : Real.sin (Ω*k) = 0 := by
  rw [Ω,mul_comm]
  simpa using Real.sin_int_mul_two_pi_sub 0 k

theorem cos_int (k : ℤ) : Real.cos (Ω*k) = 1 := by
  rw [Ω,mul_comm,Real.cos_int_mul_two_pi]

theorem B₁_int (k : ℤ) : B₁ k = 2*k/Ω := by
  rw [B₁,sin_int]
  ring

theorem B₃_int (k : ℤ) : B₃ k = -12*k/Ω^3 := by
  rw [B₃,sin_int,cos_int]
  ring

theorem B₅_int (k : ℤ) : B₅ k = 60*k/Ω^5 := by
  rw [B₅,sin_int,cos_int]
  ring

theorem c_int (a ρ g : ℝ) (k : ℤ) : c a ρ g k = k*(a-2*ρ*g^2/Ω) := by
  rw [c,B₁_int]
  ring

theorem d_int (a ρ g : ℝ) (k : ℤ) : d a ρ g k = 12*k*ρ*g^4/Ω^3 := by
  rw [d,B₃_int]
  ring

theorem e_int (a ρ g : ℝ) (k : ℤ) : e a ρ g k = -60*k*ρ*g^6/Ω^5 := by
  rw [e,B₅_int]
  ring

theorem B₁_one : B₁ 1 = 2/Ω := by simpa using B₁_int 1

theorem B₃_one : B₃ 1 = -12/Ω^3 := by simpa using B₃_int 1

theorem B₅_one : B₅ 1 = 60/Ω^5 := by simpa using B₅_int 1

theorem c_one (a ρ g : ℝ) : c a ρ g 1 = a-2*ρ*g^2/Ω := by simpa using c_int a ρ g 1

theorem d_one (a ρ g : ℝ) : d a ρ g 1 = 12*ρ*g^4/Ω^3 := by simpa using d_int a ρ g 1

theorem e_one (a ρ g : ℝ) : e a ρ g 1 = -60*ρ*g^6/Ω^5 := by simpa using e_int a ρ g 1

theorem B₁_derivative (k : ℤ) : HasDerivAt B₁ 0 (k:ℝ) := by
  have ht := hasDerivAt_id' (k:ℝ)
  have hh := ht.const_mul Ω
  have hb := (ht.sub (hh.sin.div_const Ω)).const_mul (2/Ω)
  simpa only [B₁,cos_int,one_mul,mul_one,div_self omega_pos.ne',sub_self,mul_zero] using! hb

theorem B₃_derivative (k : ℤ) : HasDerivAt B₃ 0 (k:ℝ) := by
  have ht := hasDerivAt_id' (k:ℝ)
  have hh := ht.const_mul Ω
  have hb := (((ht.const_mul (-4)).sub ((ht.const_mul 2).mul hh.cos)).add
    ((hh.sin.const_mul 6).div_const Ω)).const_mul (2/Ω^3)
  simp only [sin_int,cos_int,mul_one,one_mul,neg_zero,zero_mul,mul_zero,add_zero,
    mul_div_cancel_right₀ _ omega_pos.ne'] at hb
  norm_num at hb
  unfold B₃
  simpa only [neg_mul] using! hb

theorem c_derivative (a ρ g : ℝ) (k : ℤ) : HasDerivAt (c a ρ g) a (k:ℝ) := by
  simpa only [c,mul_one,mul_zero,sub_zero] using!
    ((hasDerivAt_id' (k:ℝ)).const_mul a).sub ((B₁_derivative k).const_mul (ρ*g^2))

theorem d_derivative (a ρ g : ℝ) (k : ℤ) : HasDerivAt (d a ρ g) 0 (k:ℝ) := by
  simpa only [d,mul_zero] using! (B₃_derivative k).const_mul (-ρ*g^4)

theorem derivative_int (a ρ g : ℝ) (k : ℤ) :
    HasDerivAt (cubic a ρ g) (-a*c a ρ g k^2/2) (k:ℝ) := by
  have ht := (d_derivative a ρ g k).sub (((c_derivative a ρ g k).pow 3).div_const 6)
  convert ht using 1
  · rfl
  norm_num
  ring

theorem derivative (a ρ g : ℝ) :
    HasDerivAt (cubic a ρ g) (-a*c a ρ g 1^2/2) 1 := by
  simpa only [Int.cast_one] using derivative_int a ρ g 1

end Squeezing.ExchangeStar
