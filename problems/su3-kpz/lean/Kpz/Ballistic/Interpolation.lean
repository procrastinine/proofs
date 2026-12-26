import Kpz.Ballistic.EndStep

/-!
# Interpolation of successive volume differences

A uniform geometric bound on a difference of expectations also
controls its first field derivative, provided the second derivative
grows at most quadratically in the length. Use a difference quotient
with step equal to the square root of the geometric rate.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic


namespace Interpolation
open Set

lemma slope {f g k : ℝ → ℂ} {C D x h : ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (k t) t)
    (hD : 0 ≤ D) (hk : ∀ t, ‖k t‖ ≤ D) (hh : 0 < h)
    (h₀ : ‖f x‖ ≤ C*h^2) (h₁ : ‖f (x+h)‖ ≤ C*h^2) :
    ‖g x‖ ≤ (2*C+D)*h := by
  have hv (t : ℝ) (ht : t ∈ Set.Icc x (x+h)) : ‖g t - g x‖ ≤ D*h := by
    refine ((convex_Icc x (x+h)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ => (hg u).hasDerivWithinAt) (fun u _ => hk u)
      (left_mem_Icc.mpr (by linarith)) ht).trans ?_
    rw [Real.norm_of_nonneg (sub_nonneg.mpr ht.1)]
    exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) hD
  have hd (t : ℝ) : HasDerivAt (fun u => f u - u • g x) (g t-g x) t := by
    simpa only [Pi.sub_def,one_smul] using (hf t).sub ((hasDerivAt_id' t).smul_const (g x))
  have he := (convex_Icc x (x+h)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hd t).hasDerivWithinAt) hv
    (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
  rw [add_sub_cancel_left,Real.norm_of_nonneg hh.le,add_smul,
    show f (x+h)-(x • g x + h • g x) - (f x - x • g x) = f (x+h)-f x - h • g x by abel] at he
  have hx := norm_le_norm_sub_add (h • g x) (f (x+h)-f x)
  rw [norm_smul,Real.norm_of_nonneg hh.le,norm_sub_rev] at hx
  apply le_of_mul_le_mul_left _ hh
  exact hx.trans ((add_le_add he ((norm_sub_le _ _).trans
    (add_le_add h₁ h₀))).trans_eq (by ring))

lemma increments {C D ρ : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D) (hp : 0 < ρ) (hp' : ρ < 1) :
    ∃ B b : ℝ, 0 ≤ B ∧ 0 < b ∧ b < 1 ∧
      ∀ (n : ℕ), 2 ≤ n → ∀ f g k : ℝ → ℂ,
      (∀ t, HasDerivAt f (g t) t) → (∀ t, HasDerivAt g (k t) t) →
      (∀ t, |t| ≤ 2 → ‖f t‖ ≤ C * ρ^n) →
      (∀ t, ‖k t‖ ≤ D*(n:ℝ)^2) → ∀ x, |x| ≤ 1 → ‖g x‖ ≤ B*b^n := by
  let a := Real.sqrt ρ
  let b := Real.sqrt a
  have ha : 0 < a := Real.sqrt_pos.mpr hp
  have ha' : a < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hp')
  have hb : 0 < b := Real.sqrt_pos.mpr ha
  have hb' : b < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using ha')
  obtain ⟨L,hL⟩ := (tendsto_pow_const_mul_const_pow_of_lt_one 2 hb.le hb').bddAbove_range
  refine ⟨2*C+D*|L|,b,by positivity,hb,hb',?_⟩
  intro n _ f g k hf hg ht hk x hx
  have hh : 0 < a^n := by positivity
  have hm : (a^n)^2 = ρ^n := by rw [← pow_mul,mul_comm,pow_mul,Real.sq_sqrt hp.le]
  refine (slope (C:=C) hf hg (by positivity) hk hh (by rw [hm]; exact ht _ (by linarith))
    (by rw [hm]; apply ht; exact (abs_add_le _ _).trans (by
      rw [abs_of_pos hh]; linarith [pow_le_one₀ ha.le ha'.le (n:=n)]))).trans ?_
  have he : (n:ℝ)^2*b^n ≤ |L| := (show (n:ℝ)^2*b^n ≤ L from hL ⟨n,rfl⟩).trans (le_abs_self L)
  rw [show a^n = b^n*b^n by rw [← mul_pow,Real.mul_self_sqrt ha.le],← mul_assoc,
    add_mul (2*C),mul_assoc D]
  refine mul_le_mul_of_nonneg_right (add_le_add ?_ (mul_le_mul_of_nonneg_left he hd)) (by positivity)
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hb.le hb'.le)

end Interpolation

end Kpz.Ballistic
