module

public import Squeezing.IsingSharp

@[expose] public section

/-!
# Bounds on the repeated-index terms in the cubic test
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

theorem tr_error (hV : d.Reach V) :
    ∑ i, |u*(d.localX i*d.D₂ i)| * |d.error u v i| ≤
      N * (Real.sqrt V * (x*h)) * (x*h) := by
  have ha := H.pos
  have hb := H.root
  apply le_of_sq_le_sq _ (by positivity)
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  simp only [sq_abs]
  exact (mul_le_mul (H.D_sq hV) H.err_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity)).trans_eq (by ring)

theorem repeated (hV : d.Reach V) :
    |∑ i, u^3 * d.localX i * (-3*d.totalSlope i*d.D₂ i + 2*d.D₃ i)| ≤
      (N*h)*(a*Real.sqrt V*(5*x^2+3*x^3)) := by
  have hx := H.root
  have hp := H.pos
  have hs := H.h_le
  let f (i : Fin N) := |u*(d.localX i*d.D₂ i)|
  have ht (i : Fin N) :
      |u^3*d.localX i*(-3*d.totalSlope i*d.D₂ i + 2*d.D₃ i)| ≤
        (a*x)*(3*(f i*|d.error u v i|)+5*f i) := by
    have he : u^3*d.localX i*(-3*d.totalSlope i*d.D₂ i+2*d.D₃ i) =
        u*(-3*(u*(d.localX i*d.D₂ i))*(d.error u v i-v) + 2*u*(u*d.localX i)*d.D₃ i) := by
      rw [Angles.error]; ring
    rw [he,abs_mul]
    refine mul_le_mul H.u_le ?_ (abs_nonneg _) (mul_nonneg H.pol.le hx)
    refine (abs_add_le _ _).trans ?_
    have hd : |2*u*(u*d.localX i)*d.D₃ i| ≤ 2*f i := by
      have hD := d.D_abs i
      have h₁ := mul_le_mul H.u_one hD (abs_nonneg _) zero_le_one
      rw [one_mul] at h₁
      have h₂ := mul_le_mul_of_nonneg_left h₁ (abs_nonneg (u*d.localX i))
      unfold f
      rw [←mul_assoc u (d.localX i),abs_mul _ (d.D₂ i),
        abs_of_nonneg ((abs_nonneg _).trans hD)]
      rw [abs_mul,abs_mul,abs_mul (2:ℝ),abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith only [h₂]
    have hf : 0 ≤ f i := abs_nonneg _
    have hl := mul_le_mul_of_nonneg_left
      ((abs_sub _ v).trans (add_le_add le_rfl H.v_one) :
        |d.error u v i-v| ≤ |d.error u v i|+1) hf
    rw [abs_mul,abs_mul (-3:ℝ),abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 3)]
    change 3*f i* _ + _ ≤ _
    linarith only [hl,hd]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ht i).trans ?_)
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  have hc : ∑ i, f i ≤ N*(Real.sqrt V*(x*h)) := sum_le (by positivity) (H.D_sq hV)
  have hm := H.tr_error hV
  change (∑ i, f i * |d.error u v i|) ≤ _ at hm
  have ha := H.pol
  have hu := mul_nonneg ha.le hx
  linarith only [mul_le_mul_of_nonneg_left hc hu,mul_le_mul_of_nonneg_left hm hu,
    mul_le_mul_of_nonneg_left hs (show 0 ≤ N*a*Real.sqrt V*x^3*h by positivity)]

theorem shift_cost (hV : d.Reach V) (i : Fin N) :
    |d.localX i * d.error u v i| ≤ 1+a*x*Real.sqrt V := by
  have ha := Real.le_sqrt_of_sq_le (show |d.localX i*d.totalSlope i|^2 ≤ V by
    rw [sq_abs]; exact (d.local_slope i).trans (d.patch_le hV i))
  rw [Angles.error,mul_add,mul_left_comm]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul (d.localX i) v]
  linarith only [mul_le_mul H.u_le ha (abs_nonneg _) (mul_nonneg H.pol.le H.root),
    mul_le_mul (d.localX_bound i) H.v_one (abs_nonneg _) zero_le_one]

theorem replacement (hV : d.Reach V) :
    |∑ i, d.localX i * ((u*d.totalSlope i)^3 + v^3)| ≤
      (N*h)*(3*x+4*x^2+a*Real.sqrt V*x^3) := by
  have hx := H.root
  have hp := H.pos
  have ht (i : Fin N) : |d.localX i*((u*d.totalSlope i)^3+v^3)| ≤
      3*|d.error u v i|+(4+a*x*Real.sqrt V)*d.error u v i^2 := by
    let e := d.error u v i
    have he : d.localX i*((u*d.totalSlope i)^3+v^3) =
        d.localX i*(3*e*v^2-3*e^2*v)+(d.localX i*e)*e^2 := by
      unfold e Angles.error; ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul _ (e^2),abs_of_nonneg (sq_nonneg e)]
    have h₁ : |3*e*v^2| ≤ 3*|e| := by
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3),abs_pow]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) H.v_one)
    have h₂ : |3*e^2*v| ≤ 3*e^2 := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 3*e^2)]
      exact mul_le_of_le_one_right (by positivity) H.v_one
    have h₃ := (abs_sub _ _).trans (add_le_add h₁ h₂)
    have h₄ := mul_le_mul (d.localX_bound i) h₃ (abs_nonneg _) zero_le_one
    change _ ≤ 3*|e|+(4+a*x*Real.sqrt V)*e^2
    have hh : |d.localX i*e| ≤ 1+a*x*Real.sqrt V := H.shift_cost hV i
    linarith only [h₄,mul_le_mul_of_nonneg_right hh (sq_nonneg e)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ht i).trans ?_)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  have ha := H.pol
  linarith only [H.err_abs,
    mul_le_mul_of_nonneg_left H.err_sq (show 0 ≤ 4+a*x*Real.sqrt V by positivity),
    mul_le_mul_of_nonneg_left H.h_le (show 0 ≤ N*h*x^2*(4+a*x*Real.sqrt V) by positivity)]

end Budget

end Squeezing.Ising
