module

public import Quench.Massive.Strip
public import Quench.Massive.Midpoint

/-!
# Exponential quadrature for a complex translate of the midpoint grid
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace Quench.Bethe.Massive

variable {n j : ℕ} {r a b : ℝ} {z c : ℂ}

theorem decay_translate (a b : ℝ) : decay b * exp (2*π*a) = decay (b-a) := by
  rw [decay,decay,← exp_add]; congr 1; ring

theorem node_lt (hn : 0 < n) (hq : decay b^n * widthFactor c < 1) (i : Fin n) :
    |(node n c i).im| < b := by
  by_contra! h
  have hu : 1 ≤ decay b * exp (2*π*|(node n c i).im|) := by
    rw [decay_translate,decay,Real.one_le_exp_iff]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith [pi_pos]) (sub_nonpos.mpr h)
  have hw := one_le_pow₀ hu (n := n)
  rw [mul_pow,node_height hn] at hw
  exact hq.not_ge hw

theorem harmonic_height (m : ℤ) (z : ℂ) :
    ‖harmonic m z‖ ≤ exp (2*π*|z.im|)^m.natAbs := by
  rw [harmonic_norm,← exp_nat_mul,exp_le_exp,
    ← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  have h : -((m:ℝ)*z.im) ≤ |(m:ℝ)| * |z.im| := by rw [← abs_mul]; exact neg_le_abs _
  linarith [mul_le_mul_of_nonneg_left h pi_pos.le]

namespace Strip

variable {f : ℂ → ℂ} {M t : ℝ}
variable (hf : Strip f b M)
include hf

theorem nonneg (hb : 0 ≤ b) : 0 ≤ M :=
  (norm_nonneg _).trans (hf.bound 0 (by simpa))

theorem slice_periodic (ht : |t| ≤ b) : Function.Periodic (slice f t) 1 := by
  intro z
  simp only [slice,Complex.add_re,Complex.one_re,Complex.ofReal_add,Complex.ofReal_one]
  rw [add_right_comm]
  exact hf.periodic _ (by simpa using ht)

theorem slice_summable (ht : |t| < b) : Summable (coeff (slice f t)) := by
  have hs : Summable (fun m : ℤ => M * decay (b-|t|) ^ m.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    have h := (summable_geometric_of_lt_one (decay_pos _).le (decay_lt (sub_pos.mpr ht))).mul_left M
    simp only [Int.natAbs_neg,Int.natAbs_natCast]
    exact ⟨h,h⟩
  refine hs.of_norm_bounded ?_
  intro m
  rw [hf.slice_coeff ht.le,norm_mul,← decay_translate,mul_pow,← mul_assoc]
  have he := harmonic_height m (t*Complex.I)
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.I_im,mul_one,Complex.ofReal_im,
    zero_mul,add_zero] at he
  have h := hf.estimate ((abs_nonneg _).trans ht.le) m
  exact mul_le_mul h he (norm_nonneg _) ((norm_nonneg _).trans h)

theorem expansion (hz : |z.im| < b) :
    HasSum (fun m => coeff f m * harmonic m z) (f z) := by
  have hc : Continuous (fun x : ℝ => slice f z.im x) := by
    simp only [slice,Complex.ofReal_re]
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (hf.diff (x + (z.im:ℂ)*Complex.I) (by simpa using hz.le)).continuousAt.comp
      (f := fun y : ℝ => (y:ℂ) + (z.im:ℂ)*Complex.I) (by fun_prop)
  have h := real_expansion (hf.slice_periodic hz.le) hc (hf.slice_summable hz) z.re
  have hx (m : ℤ) : coeff (slice f z.im) m * harmonic m z.re = coeff f m * harmonic m z := by
    rw [hf.slice_coeff hz.le,mul_assoc,← harmonic_add,add_comm,Complex.re_add_im]
  simpa only [hx,slice,Complex.ofReal_re,Complex.re_add_im] using h

theorem error (hn : 0 < n) (hq : decay b^n * widthFactor c < 1) :
    ‖average n c f - mean f‖ ≤ 2*M*(decay b^n * widthFactor c)*(1-decay b^n * widthFactor c)⁻¹ := by
  have hb := (abs_nonneg _).trans (node_lt hn hq ⟨0,hn⟩).le
  rw [← coeff_zero]
  exact quadrature hn (fun i => hf.expansion (node_lt hn hq i)) (hf.estimate hb)
    (decay_pos b).le hq

theorem error_le (hn : 0 < n) (hq : decay b^n * widthFactor c ≤ 1/2) :
    ‖average n c f - mean f‖ ≤ 4*M*(decay b^n * widthFactor c) := by
  have hq' : decay b^n * widthFactor c < 1 := by linarith
  have hm := hf.nonneg ((abs_nonneg _).trans (node_lt hn hq' ⟨0,hn⟩).le)
  have hi : (1-decay b^n * widthFactor c)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-decay b^n * widthFactor c)]
    linarith
  exact (hf.error hn hq').trans ((mul_le_mul_of_nonneg_left hi
    (by have := decay_pos b; have := widthFactor_pos c; positivity)).trans_eq (by ring))

end Strip

end Quench.Bethe.Massive
end
