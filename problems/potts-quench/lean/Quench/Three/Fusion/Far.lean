module

public import Quench.Three.Fusion.Spectral
public import Quench.Three.Fusion.Charge
public import Mathlib.Topology.Instances.Matrix

/-!
# The colour sectors at the end of the spectral strip

Since the row has finitely many sites, its entries are polynomials in
the weight. The limiting angle at large imaginary part therefore gives
the limiting matrix. The result is uniform in the real part.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Complex

theorem tan_exp (z : ℂ) :
    Complex.tan z = I * (1 - exp (2*(z*I))) / (1 + exp (2*(z*I))) := by
  have he : exp (z*I) * exp (-z*I) = 1 := by
    rw [neg_mul, exp_neg, mul_inv_cancel₀ (exp_ne_zero _)]
  have hp : 1 + exp (2*(z*I)) = 2 * exp (z*I) * Complex.cos z := by
    rw [two_mul, exp_add, ← he, ← mul_add, exp_mul_I, exp_mul_I, cos_neg, sin_neg]
    ring
  have hm : I * (1 - exp (2*(z*I))) = 2 * exp (z*I) * Complex.sin z := by
    rw [two_mul, exp_add, ← he, ← mul_sub, exp_mul_I, exp_mul_I, cos_neg, sin_neg]
    linear_combination -2 * (Complex.cos z + Complex.sin z * I) * Complex.sin z * I_sq
  rw [hp, hm, mul_div_mul_left _ _ (mul_ne_zero two_ne_zero (exp_ne_zero _)),
    tan_eq_sin_div_cos]

variable {A : Type*} {l : Filter A} {f : A → ℂ} {n : ℕ}

theorem large_tan (h : Tendsto (fun i => (f i).im) l atTop) :
    Tendsto (fun i => Complex.tan (f i)) l (𝓝 I) := by
  have he : Tendsto (fun i => exp (2*(f i*I))) l (𝓝 0) := by
    apply tendsto_exp_nhds_zero_iff.mpr
    simpa [Function.comp_def] using
      tendsto_neg_atTop_atBot.comp (h.const_mul_atTop (show (0 : ℝ) < 2 by norm_num))
  have ht := ((tendsto_const_nhds (x := I)).mul
    ((tendsto_const_nhds (x := 1)).sub he)).div ((tendsto_const_nhds (x := 1)).add he)
      (by norm_num)
  simp only [sub_zero, add_zero, mul_one, div_one] at ht
  simp only [tan_exp]
  exact ht

def apex := D₃ * I

theorem apex_sq : apex ^ 2 = -3 := by
  rw [apex, mul_pow, D₃_sq, I_sq]
  norm_num

theorem apex_p : 3 + apex ≠ 0 := by
  intro h
  have f := apex_sq
  rw [show apex = -3 by linear_combination h] at f
  norm_num at f

theorem apex_m : 3 + -apex ≠ 0 := by
  intro h
  have f := apex_sq
  rw [show apex = 3 by linear_combination -h] at f
  norm_num at f

theorem shifted_sum : shifted (-apex) + shifted apex = -1 := by
  unfold shifted
  field_simp [apex_p, apex_m]
  linear_combination -apex_sq

theorem shifted_quad : 3 * shifted apex ^ 2 + 3 * shifted apex + 1 = 0 := by
  unfold shifted
  field_simp [apex_p]
  linear_combination apex_sq

theorem large_param (h : Tendsto (fun i => (f i).im) l atTop) :
    Tendsto (fun i => param (f i)) l (𝓝 apex) := by
  apply (tendsto_const_nhds (x := D₃)).mul
  apply large_tan (f := fun i => θ (f i))
  simpa only [θ_im] using h.const_mul_atTop ell_pos

theorem continuous_transfer (n : ℕ) :
    Continuous fun z : ℂ => transfer Colour (finRotate n) z := by
  refine continuous_matrix fun a b => ?_
  simp only [transfer, Matrix.of_apply]
  exact continuous_finsetProd _ fun _ _ => by fun_prop

theorem continuous_remainder (n : ℕ) :
    Continuous fun p : ℂ × ℂ => remainder Colour n p.1 p.2 := by
  exact (((continuous_transfer n).comp continuous_fst).matrix_transpose.mul
    ((continuous_transfer n).comp continuous_snd)).sub continuous_const

/-- The inversion remainder converges to the sum of colour shifts without
any restriction on the real part of the spectral parameter. -/
theorem large_Z (hn : 0 < n) (h : Tendsto (fun i => (f i).im) l atTop) :
    Tendsto (fun i => Z n (f i)) l (𝓝 (colourShift n 1 + colourShift n 2)) := by
  have hx := large_param h
  have hp : Tendsto (fun i => shifted (param (f i))) l (𝓝 (shifted apex)) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add hx) apex_p
  have hm : Tendsto (fun i => shifted (-param (f i))) l (𝓝 (shifted (-apex))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add hx.neg) apex_m
  rw [← remainder_end hn shifted_sum shifted_quad]
  refine ((continuous_remainder n).continuousAt.tendsto.comp (hm.prodMk_nhds hp)).congr' ?_
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with i hi
  exact (Z_param n hi.ne').symm

theorem large_Wpair (hn : 0 < n) (h : Tendsto (fun i => (f i).im) l atTop) :
    Tendsto (fun i => Wpair n (f i)) l (𝓝 (1 + colourShift n 1 + colourShift n 2)) := by
  have hm := large_Z hn (f := fun i => f i-1/2) (by simpa using h)
  have hp := large_Z hn (f := fun i => f i+1/2) (by simpa using h)
  have e : (colourShift (K := ℂ) n 1 + colourShift n 2) * (colourShift n 1 + colourShift n 2) -
      1 = 1 + colourShift n 1 + colourShift n 2 := by
    simp only [Matrix.mul_add, Matrix.add_mul, colourShift_mul,
      show (1+1 : Colour) = 2 from rfl, show (1+2 : Colour) = 0 from rfl,
      show (2+1 : Colour) = 0 from rfl, show (2+2 : Colour) = 1 from rfl,
      colourShift_zero]
    abel
  rw [← e]
  refine ((hm.mul hp).sub (tendsto_const_nhds (x := 1))).congr' ?_
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with i hi
  rw [second_fusion hn hi.ne', add_sub_cancel_left]

end Quench.Potts.Three.Spectral
end
