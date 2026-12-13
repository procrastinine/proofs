module

public import Squeezing.IsingBudget

@[expose] public section

/-!
# The sharp coefficient from two orthogonal projections
-/

noncomputable section
namespace Squeezing.Ising
open ChainOperators Exchange Mixed ThermalQuench
open scoped InnerProductSpace
variable {N : ℕ} {S T : Finset (Fin N)} {i j k : Fin N}
  {p r q s t m u v w a b x y z : ℝ}

variable {d : Angles N} {V W h c : ℝ}
namespace Budget
variable (H : Budget d u v c h x a)
include H

theorem split :
    27*(u^2*d.mass)^2 * normSq (d.signal u v c) ≤ 4*a^4*(N*(x*h)^2)^3 := by
  obtain ⟨w,hu,_,hc⟩ := H.reading
  let A := w^2*d.mass
  let B := normSq (d.signal u v c)
  have ha : 0 ≤ A := mul_nonneg (sq_nonneg _) d.mass_nn
  have hb : 0 ≤ B := normSq_nonneg _
  have hl := pow_le_pow_left₀ (add_nonneg ha hb) hc 3
  have hh : 27*A^2*B ≤ 4*(N*(x*h)^2)^3 := by
    linarith only [hl,mul_nonneg (sq_nonneg (A-2*B)) (by positivity : 0 ≤ 4*A+B)]
  change 27*(u^2*d.mass)^2 * B ≤ _
  rw [hu]
  unfold A at hh
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ a^4)]

theorem contraction (hw : 0 ≤ W)
    (ht : (-u*d.cubicSum)^2 ≤ W^2*d.mass * (6*normSq (d.signal u v c))) :
    |u^3*d.cubicSum| ≤ (N*h)*(2*Real.sqrt 2/3*(a^2*W)*x^3) := by
  have hm := d.mass_nn
  have hx := H.root
  have hh := H.pos
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr H.size
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  apply le_of_mul_le_mul_right _ (show 0 < N*h^2 by positivity)
  refine (mul_le_mul_of_nonneg_left H.mass_ge (sq_nonneg _)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left ht (show 0 ≤ u^4*d.mass by positivity)
  have h₂ := mul_le_mul_of_nonneg_left H.split (sq_nonneg W)
  have hr : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [mul_pow (N*h),mul_pow (_*(a^2*W)),mul_pow _ (a^2*W),div_pow,mul_pow (2:ℝ) (Real.sqrt 2),hr]
  have hl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le H.h_le 2)
    (show 0 ≤ (N:ℝ)^3 * h^4 * W^2 * a^4 * x^6 by positivity)
  linarith only [h₁,h₂,hl]

theorem cubic (hv : d.Reach V) :
    |u^3*d.cubicSum| ≤ (N*h)*(2*Real.sqrt 2/3*(a^2*V)*x^3) :=
  H.contraction (le_trans (Nat.cast_nonneg _) (hv ⟨0,H.size⟩)) (d.cubic_power hv u v c)

theorem cubic_total :
    |u^3*d.cubicSum| ≤ (N*h)*(2*Real.sqrt 2/3*(a^2*d.mass)*x^3) :=
  H.contraction d.mass_nn (d.cubic_full u v c)

end Budget

end Squeezing.Ising
