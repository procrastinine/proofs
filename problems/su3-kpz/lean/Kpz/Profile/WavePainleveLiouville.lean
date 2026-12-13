module

public import Kpz.Profile.WavePainleveEstimate
public import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# A bounded function with monotone weighted derivative
-/

@[expose] public section

noncomputable section

open Set Filter Real
open scoped Topology

namespace Kpz.Profile.Painleve


/-- After the substitution x = sinh u, any nonzero value of J forces
a uniform positive or negative derivative on a whole half-line. -/
lemma bounded_flux {f p J : ℝ → ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hp : ∀ x, 0 < p x ∧ p x ≤ 2*(|x|+11))
    (hd : ∀ x, HasDerivAt f (4*J x/p x) x) (hj : Monotone J) :
    ∀ x, J x = 0 := by
  let F := f ∘ sinh
  have hv (x : ℝ) : p (sinh x) ≤ 24*cosh x := by
    have hm : |sinh x| ≤ cosh x := by
      nlinarith only [cosh_sq x,sq_abs (sinh x),cosh_pos x,abs_nonneg (sinh x)]
    linarith only [(hp (sinh x)).2,hm,one_le_cosh x]
  have he (x : ℝ) :
      HasDerivAt F (4*J (sinh x) / p (sinh x) * cosh x) x :=
    (hd _).comp x (hasDerivAt_sinh x)
  have hpos (x : ℝ) : 0 < p (sinh x) := (hp _).1
  intro s
  obtain ⟨a,rfl⟩ : ∃ a, s = sinh a := ⟨arsinh s,(sinh_arsinh s).symm⟩
  rcases lt_trichotomy 0 (J (sinh a)) with h|h|h
  · let c := J (sinh a)/6
    have hc : 0 < c := by unfold c; positivity
    have ht : c*((a+2/c)-a) ≤ F (a+2/c)-F a := by
      apply estimate (le_add_of_nonneg_right (by positivity))
      intro x hx
      refine ⟨_,(he x).hasDerivWithinAt,?_⟩
      rw [div_mul_eq_mul_div,le_div_iff₀ (hpos x)]
      have hi := hj (sinh_le_sinh.mpr hx.1)
      have hm := mul_le_mul_of_nonneg_left (hv x) hc.le
      unfold c at *
      linarith only [hm,mul_le_mul_of_nonneg_right hi (cosh_pos x).le]
    rw [add_sub_cancel_left,mul_div_cancel₀ _ hc.ne'] at ht
    unfold F at ht
    simp only [Function.comp_apply] at ht
    linarith only [ht,(hf (sinh a)).1,(hf (sinh (a+2/c))).2]
  · exact h.symm
  · let c := -J (sinh a)/6
    have hc : 0 < c := div_pos (neg_pos.mpr h) (by norm_num)
    have ht : c*(a-(a-2/c)) ≤ -F a - -F (a-2/c) := by
      apply estimate (f:=fun z => -F z) (sub_le_self _ (by positivity))
      intro x hx
      refine ⟨_,(he x).neg.hasDerivWithinAt,?_⟩
      rw [div_mul_eq_mul_div,← neg_div,le_div_iff₀ (hpos x)]
      have hi := hj (sinh_le_sinh.mpr hx.2)
      have hm := mul_le_mul_of_nonneg_left (hv x) hc.le
      unfold c at *
      linarith only [hm,mul_le_mul_of_nonneg_right hi (cosh_pos x).le]
    rw [sub_sub_cancel,mul_div_cancel₀ _ hc.ne'] at ht
    unfold F at ht
    simp only [Function.comp_apply] at ht
    linarith only [ht,(hf (sinh a)).1,(hf (sinh (a-2/c))).2]

end Kpz.Profile.Painleve

