module

public import Squeezing.SpinWavePlane

@[expose] public section

/-!
# Finite two-sided bounds for the spin noise and signal on the same clock
-/

noncomputable section
namespace Squeezing.SpinWave
open Filter Real RotationSpectrum
open scoped Topology

open scoped InnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {t c η m K p γ q : ℝ}

variable {u v : ℝ}

theorem scale_pos (ht : 1 ≤ t) (hp : 0 ≤ p) : 0 < scale t p := by
  have ht' := zero_lt_one.trans_le ht
  unfold scale
  positivity

theorem scale_mul (ht : 1 ≤ t) : scale t p * t^2 = 1 + t^2*p := by
  have ht' := zero_lt_one.trans_le ht
  rw [scale,add_mul,div_mul_cancel₀ _ (by positivity),mul_comm p]

theorem transfer (hk : 1 ≤ K) (ht : 1 ≤ t)
    (hp : 0 ≤ p) (hp' : p ≤ K^2) (hg : |γ| ≤ K) :
    scale t p * (u^2+v^2) ≤
      4*K^2 * (u^2 + (t*u)^2*p + (γ*t*u+v)^2) := by
  have h1 := one_le_pow₀ (n:=2) hk
  have h2 := one_le_pow₀ (n:=2) ht
  have h3 := pow_le_pow_left₀ (abs_nonneg _) hg 2
  rw [sq_abs] at h3
  have hw := scale_pos ht hp
  have hs : scale t p ≤ 2*K^2 := by
    have hh := one_div_le_one_div_of_le zero_lt_one h2
    rw [one_div_one] at hh
    unfold scale
    linarith
  have h4 : u^2 + v^2 ≤ 4*K^2*t^2*u^2 + 2*(γ*t*u+v)^2 := by
    have hv := one_le_mul_of_one_le_of_one_le h1 h2
    linear_combination sq_nonneg (2*γ*t*u+v) + 2*(t*u)^2*h3 + u^2*hv +
      sq_nonneg (K*t*u)
  apply (mul_le_mul_of_nonneg_left h4 hw.le).trans
  have he := scale_mul (p:=p) ht
  linear_combination 4*K^2*u^2*he + 2*(γ*t*u+v)^2*hs

namespace Plane
variable {S : E →ₗ[ℝ] F} {b g : E} {h r : F}
variable (a : Plane S b g h r K)
include a

/-- Necessary cost for every nonzero transverse axis, with the signal
and both transverse readings from one state. -/
theorem necessary (ht : 1 ≤ t) (hg : |γ| ≤ K) (hw : ‖g‖ ≤ K)
    (hm : m ≤ 1) (hx : Axis (reading S b g h r γ t) (S b) m q) :
    scale t (‖g‖^2) ≤ 16*K^6*q := by
  obtain ⟨hm',u,v,huv,hx⟩ := hx
  have hq := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans hx) huv
  have hq' := nonneg_of_mul_nonneg_left hq (pow_pos hm' 2)
  have hq'' : q * m^2 ≤ q :=
    mul_le_of_le_one_right hq' (by nlinarith)
  apply le_of_mul_le_mul_right _ huv
  apply (transfer a.large ht (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hw 2) hg).trans
  have hh := hx.trans (mul_le_mul_of_nonneg_right hq'' huv.le)
  linear_combination 4*K^2*a.coefficient (γ:=γ) (t:=t) u v + 16*K^6*hh

/-- The axis which subtracts just the uniform precession already
attains the bound up to a constant. -/
theorem attainable (ht : 1 ≤ t) (hg : 1 ≤ γ*K) (hm : 1 ≤ m*K) :
    Axis (reading S b g h r γ t) (S b) m (8*K^6*scale t (‖g‖^2)) := by
  have hk := a.positive
  have hm' := pos_of_mul_pos_left (zero_lt_one.trans_le hm) hk.le
  refine ⟨hm',1,-(γ*t),by positivity,?_⟩
  apply (a.axis_error γ t).trans
  have hh : 1 ≤ K^4 * m^2 * γ^2 := by
    have hi := one_le_pow₀ (n:=2) (one_le_mul_of_one_le_of_one_le hm hg)
    convert hi using 1
    ring
  have hs := scale_pos (p:=‖g‖^2) ht (sq_nonneg _)
  rw [←scale_mul ht,neg_sq,one_pow]
  linear_combination (8*K^2*scale t (‖g‖^2)*t^2)*hh +
    (8*K^6*m^2)*hs

end Plane

end Squeezing.SpinWave
