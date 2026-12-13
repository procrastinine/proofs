module

public import Quench.Bethe.RealPair

/-!
# Dressing a kernel and checking positivity from its Fourier pair
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Bethe

open MeasureTheory Set Real
open scoped ComplexConjugate


open FourierTransform

variable {f g F G : ℝ → ℝ}

theorem RealPair.wave (h : RealPair f F) (x t : ℝ) :
    (∫ y : ℝ, cos (2*π*t*(x-y)) * f y) = cos (2*π*t*x) * F t := by
  let w (u : ℝ) := Complex.exp (↑u * Complex.I)
  let b (y : ℝ) := w (2*π*t*(x-y)) * promote f y
  have hi : Integrable b :=
    (show Integrable (promote f) from h.integral.ofReal).bdd_mul (by unfold w; fun_prop)
      (c := 1) (by filter_upwards with u; exact (Complex.norm_exp_ofReal_mul_I _).le)
  have hh := h.transform t
  rw [Real.fourier_real_eq_integral_exp_smul] at hh
  have hb : (∫ y : ℝ, b y) = w (2*π*t*x) * ↑(F t) := by
    rw [← hh,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    simp only [b,w,smul_eq_mul,← mul_assoc,← Complex.exp_add,
      ← add_mul,← Complex.ofReal_add]
    congr 4
    ring
  have hr := integral_re hi
  rw [hb] at hr
  simpa only [b,w,RCLike.re_to_complex,promote,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero, Complex.exp_ofReal_mul_I_re] using hr

theorem RealPair.product (h : RealPair f F) (h' : RealPair g G) (x : ℝ) :
    (∫ y, f (x-y) * g y) = ∫ t, cos (2*π*t*x) * (F t * G t) := by
  have hi : Integrable (Function.uncurry
       (fun y t : ℝ => cos (2*π*t*(x-y)) * (g y * F t))) (volume.prod volume) :=
    (h'.integral.mul_prod h.dual).bdd_mul (by fun_prop)
      (c := 1) (by filter_upwards with u; simp only [Real.norm_eq_abs]; exact abs_cos_le_one _)
  calc
    _ = ∫ y : ℝ, ∫ t : ℝ, cos (2*π*t*(x-y)) * (g y * F t) := by
      apply integral_congr_ae
      filter_upwards with y
      rw [← h.cosine (x-y),← integral_mul_const]
      exact integral_congr_ae (.of_forall fun t => by ring)
    _ = _ := by
      rw [integral_integral_swap hi]
      apply integral_congr_ae
      filter_upwards with t
      simp_rw [← mul_assoc]
      rw [integral_mul_const,h'.wave]
      ring

theorem RealPair.squares (h : RealPair f F) (hp : ∀ t, 0 ≤ F t)
    {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    0 ≤ ∑ i, v i * ∑ j, f (u i - u j) * v j := by
  let r (i j : ι) (t : ℝ) := cos (2*π*t*(u i-u j))*F t*v j
  have hi : ∀ i j, Integrable (r i j) := fun i j =>
    (h.dual.bdd_mul (by fun_prop) (c := 1)
      (by filter_upwards with t; rw [Real.norm_eq_abs]; exact abs_cos_le_one _)).mul_const _
  have hj : ∀ i, (∑ j, f (u i - u j) * v j) = ∫ t, ∑ j, r i j t := by
    intro i
    rw [integral_finsetSum _ (fun j _ => hi i j)]
    simp_rw [r,integral_mul_const,h.cosine]
  simp_rw [hj,← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => (integrable_finsetSum _ fun j _ => hi i j).const_mul _)]
  apply integral_nonneg
  intro t
  change 0 ≤ ∑ i, v i * ∑ j, r i j t
  let a (i : ι) := v i * cos (2*π*t*u i)
  let b (i : ι) := v i * sin (2*π*t*u i)
  suffices ∑ i, v i * ∑ j, r i j t =
      ((∑ i, a i)^2 + (∑ i, b i)^2) * F t by
    rw [this]
    exact mul_nonneg (by positivity) (hp t)
  simp only [sq, Finset.mul_sum,← Finset.sum_add_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [r,a,b,mul_sub,cos_sub]
  ring

end Quench.Bethe
end
