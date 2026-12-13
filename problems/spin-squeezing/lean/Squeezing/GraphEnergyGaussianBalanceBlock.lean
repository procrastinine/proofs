module

public import Squeezing.GraphEnergyGaussianBalanceTransfer

@[expose] public section

/-!
# Radial control on blocks of the Gibbs square root

The block mass may vanish. Homogeneous inequalities allow the radial
error and the spin commutator to be summed without dividing by small
conditional probabilities.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

open GibbsSymmetry RotationSpectrum.Radius

variable {N : ℕ} {w : Magnet N} {β a D : ℝ}
open Finset
variable {m : ℝ}
variable {X Y T : Op N}
variable {ι : Type} [Fintype ι] {f : w.Frame}


theorem norm_bound {x b v : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (hm : 0 < m)
    (hv : |x^2-(m*b)^2| ≤ b*v) :
    (m*b-x)^2 ≤ v^2/m^2 := by
  rcases hb.eq_or_lt with he|hb'
  · rw [←he,mul_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,abs_of_nonneg
      (sq_nonneg x),zero_mul] at hv
    rw [←he,mul_zero,sub_sq_comm,sub_zero]
    exact hv.trans (by positivity)
  have hu : |x-m*b| * m ≤ v := by
    apply (mul_le_mul_iff_left₀ hb').mp
    rw [mul_assoc]
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg hx (mul_nonneg hm.le hb)),
      mul_comm (x+m*b)] at hv
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hx) (abs_nonneg _)).trans
      (hv.trans_eq (mul_comm _ _))
  rw [sub_sq_comm,le_div_iff₀ (sq_pos_of_pos hm)]
  have hh := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hm.le) hu 2
  rwa [mul_pow,sq_abs] at hh

theorem skew_bound {x y b v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b)
    (hm : 0 < m) (hD : 0 ≤ D)
    (hv : |x^2-(m*b)^2| ≤ b*v) (hd : |x^2-y^2| ≤ D*b^2) :
    (x-y)^2 ≤ 2*D^2/m^2*b^2+4*D/m^4*v^2 := by
  rcases hb.eq_or_lt with he|hb'
  · rw [←he,zero_pow (by decide : 2 ≠ 0),mul_zero,abs_nonpos_iff,sub_eq_zero] at hd
    rw [(sq_eq_sq₀ hx hy).mp hd,sub_self,zero_pow (by decide : 2 ≠ 0)]
    positivity
  have hh := scaled_skew hx hy (mul_pos hm hb') hd
  have he := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs] at he
  apply hh.trans
  apply (add_le_add_right (mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ 4*(D*b^2)/(m*b)^4)) _).trans_eq
  field_simp

def radial (A : Op N) (m : ℝ) := star A*A-((m^2:ℝ):ℂ) • (1:Op N)

theorem hs_radial (A X : Op N) (m : ℝ) :
    |hs (A*X)^2 - (m*hs X)^2| ≤ hs X * hs (radial A m * X) := by
  have h := (Complex.abs_re_le_norm _).trans (hs_inner X (radial A m * X))
  rw [radial,sub_mul,scalar_mul,one_mul,mul_sub,mul_scalar,trace_sub,
    trace_smul,Complex.sub_re,Complex.re_ofReal_mul] at h
  rw [mul_pow m,hs_sq,hs_sq,star_mul]
  simpa only [radial,sub_mul,scalar_mul,one_mul,mul_assoc] using h

theorem hs_skew (A X : Op N) (hD : ‖star A*A-A*star A‖ ≤ D) :
    |hs (A*X)^2-hs (star A*X)^2| ≤ D*hs X^2 := by
  let T := star A*A-A*star A
  have h := (Complex.abs_re_le_norm _).trans (hs_inner X (T*X))
  have he := (hs_mul_left (A:=T) (B:=X)).trans (mul_le_mul_of_nonneg_right hD hs_nonneg)
  have hu := h.trans (mul_le_mul_of_nonneg_left he hs_nonneg)
  rw [hs_sq,hs_sq,star_mul,star_mul (star A),star_star]
  unfold T at hu
  rw [sub_mul,mul_sub,trace_sub,Complex.sub_re,mul_left_comm (hs X) D,←sq] at hu
  simpa only [mul_assoc] using hu


end Squeezing.GraphEnergy.Gaussian.Balance
