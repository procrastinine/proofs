module

public import Squeezing.SpinWaveResolved

@[expose] public section

/-!
# A single physical spin axis in the presence of spatial modes
-/

noncomputable section
namespace Squeezing.SpinWave
open Filter Real RotationSpectrum
open scoped Topology

open scoped InnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {t c η m K p γ q : ℝ}

/-- The cost can be witnessed with any nonzero pair of coefficients,
since dividing each coefficient by the length leaves the ratio unchanged. -/
def Axis (Y Q : F) (m q : ℝ) : Prop :=
  0 < m ∧ ∃ u v : ℝ, 0 < u^2 + v^2 ∧
       ‖u • Y + v • Q‖^2 ≤ q * m^2 * (u^2 + v^2)

def scale (t p : ℝ) := 1/t^2 + p

/-- A real linear map from axial coefficients to fluctuation vectors.
The uniform conserved quantity is S b. The coefficient h belongs to
the other initial quadrature, r is the error of the approximation. -/
structure Plane (S : E →ₗ[ℝ] F) (b g : E) (h r : F) (K : ℝ) : Prop where
  large : 1 ≤ K
  signal : 1 ≤ ‖h‖
  bounded : ‖h‖ ≤ K
  small : ‖r‖ ≤ 1/2
  lower : ∀ x, ‖x‖ ≤ K * ‖S x‖
  upper : ∀ x, ‖S x‖ ≤ K * ‖x‖
  normalized : ‖S b‖ = 1
  axial : ⟪g,b⟫_ℝ = 0
  transverse : ∀ x, ⟪h,S x⟫_ℝ = 0

def reading (S : E →ₗ[ℝ] F) (b g : E) (h r : F) (γ t : ℝ) :=
  h + S (t • g + (γ*t) • b) + r

namespace Plane
variable {S : E →ₗ[ℝ] F} {b g : E} {h r : F} {u v : ℝ}
variable (a : Plane S b g h r K)
include a

theorem positive : 0 < K := lt_of_lt_of_le zero_lt_one a.large

theorem split (u v : ℝ) :
    ‖u • h + S (u • g + v • b)‖^2 =
      u^2 * ‖h‖^2 + ‖S (u • g + v • b)‖^2 := by
  rw [norm_add_sq_real,real_inner_smul_left,a.transverse,mul_zero,mul_zero,
      add_zero,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

theorem decompose (u v : ℝ) :
    ‖u • g + v • b‖^2 = u^2 * ‖g‖^2 + v^2 * ‖b‖^2 := by
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,a.axial]
  simp only [mul_zero,add_zero,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

theorem perturb (u : ℝ) (x : E) :
    u^2 * ‖h‖^2 + ‖S x‖^2 ≤ 4 * ‖u • h + S x + u • r‖^2 := by
  have he : ‖u • h + S x‖^2 = u^2 * ‖h‖^2 + ‖S x‖^2 := by
    rw [norm_add_sq_real,real_inner_smul_left,a.transverse,mul_zero,mul_zero,
        add_zero,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have hu : |u| ≤ ‖u • h + S x‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [sq_abs,he]
    have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one a.signal 2)
      (sq_nonneg u)
    linarith [sq_nonneg ‖S x‖]
  have hr := mul_le_mul hu a.small (norm_nonneg r) (norm_nonneg _)
  have hb := norm_sub_le (u • h + S x + u • r) (u • r)
  rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs] at hb
  have hl : ‖u • h + S x‖ ≤ 2 * ‖u • h + S x + u • r‖ := by linarith
  rw [← he]
  simpa [mul_pow,show (2:ℝ)^2 = 4 by norm_num] using pow_le_pow_left₀ (norm_nonneg _) hl 2


theorem coefficient (u v : ℝ) :
    u^2 + (t*u)^2*‖g‖^2 + (γ*t*u+v)^2 ≤
      4*K^4 * ‖u • reading S b g h r γ t + v • S b‖^2 := by
  let w := γ*t*u+v
  let x := (t*u) • g + w • b
  have hx : ‖x‖^2 = (t*u)^2*‖g‖^2 + w^2*‖b‖^2 := a.decompose _ _
  have hid : u • reading S b g h r γ t + v • S b = u • h + S x + u • r := by
    simp only [reading,x,w,map_add,map_smul,smul_add,add_smul,smul_smul]
    rw [mul_comm t u,mul_comm (γ*t) u]
    abel
  have hb : 1 ≤ K^2 * ‖b‖^2 := by
    have hb := a.upper b
    rw [a.normalized] at hb
    simpa [mul_pow] using pow_le_pow_left₀ zero_le_one hb 2
  have h2 := one_le_pow₀ a.large (n:=2)
  have h4 := one_le_pow₀ a.large (n:=4)
  have hu : u^2 ≤ K^4 * (u^2 * ‖h‖^2) := by
    have hw : 1 ≤ K^4 * ‖h‖^2 := one_le_mul_of_one_le_of_one_le h4 (one_le_pow₀ a.signal)
    simpa [mul_left_comm] using mul_le_mul_of_nonneg_left hw (sq_nonneg u)
  have hg : (t*u)^2*‖g‖^2 + w^2 ≤ K^4 * ‖S x‖^2 := by
    have hw := pow_le_pow_left₀ (norm_nonneg _) (a.lower x) 2
    rw [mul_pow,hx] at hw
    linear_combination K^2*hw + w^2*hb + ((t*u)^2 * ‖g‖^2)*h2
  rw [hid]
  change u^2 + (t*u)^2*‖g‖^2 + w^2 ≤ _
  linear_combination hu + hg + K^4 * a.perturb u x

theorem axis_error (γ t : ℝ) :
    ‖(1:ℝ) • reading S b g h r γ t + (-(γ*t)) • S b‖^2 ≤
      8 * K^2 * (1+t^2 * ‖g‖^2) := by
  have he : (1:ℝ) • reading S b g h r γ t + (-(γ*t)) • S b =
      h + r + S (t • g) := by
    simp only [one_smul,reading,map_add,map_smul,neg_smul]
    abel
  have hs := norm_add_le (h + r) (S (t • g))
  have h1 := a.upper (t • g)
  rw [norm_smul,Real.norm_eq_abs] at h1
  have ha : ‖h + r + S (t • g)‖ ≤ 2*K + K*(|t| * ‖g‖) := by
    linarith only [a.large,a.bounded,a.small,norm_add_le h r,hs,h1]
  rw [he]
  apply (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans
  have ht : 0 ≤ (2 - |t| * ‖g‖)^2 := sq_nonneg _
  rw [sub_sq,mul_pow,sq_abs] at ht
  rw [add_sq,mul_pow,mul_pow,mul_pow,sq_abs]
  linear_combination K^2 * ht + 6*sq_nonneg (K*t*‖g‖)

end Plane

end Squeezing.SpinWave
