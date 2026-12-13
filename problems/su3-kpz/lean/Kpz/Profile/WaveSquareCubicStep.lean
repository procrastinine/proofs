module

public import Kpz.Profile.WaveSquareStepError
public import Mathlib.Tactic.Module

/-!
# Combining the two edge expansions

The change of the Cauchy projection can be expanded using only the
short multiplier and a comparison projection independent of it. Bounds
on the projection before and after the step absorb the cubic remainder.
-/

@[expose] public section

noncomputable section

namespace Kpz.Profile.UniformColour.Certificate.Square.Cauchy

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
  {A B T U V J K : R} {h m M : ℝ}

structure Expansion (U T J : R) (h m : ℝ) : Prop where
  linear : ‖T‖ ≤ m
  square : ‖J‖ ≤ m
  cubic : ‖U - h • T - h^2 • J‖ ≤ h^3 * m

lemma Expansion.neg (a : Expansion (V-1) (-T) J h m) : Expansion (1-V) T (-J) h m := by
  refine ⟨(norm_neg T).symm.le.trans a.linear,(norm_neg J).le.trans a.square,?_⟩
  rw [← norm_neg]
  simpa only [smul_neg,sub_eq_add_neg,neg_add_rev,neg_neg,add_comm,add_left_comm,add_assoc] using! a.cubic

lemma Expansion.error (a : Expansion U T J h m) (h₀ : 0 ≤ h) (h₁ : h ≤ 1) :
    ‖U - h • T‖ ≤ h^2 * (2*m) := by
  have hm := (norm_nonneg _).trans a.square
  refine (norm_le_norm_sub_add (U - h • T) (h^2 • J)).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  have he := mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one h₀ h₁ (by decide : 2 ≤ 3)) hm
  linarith only [he,a.cubic,mul_le_mul_of_nonneg_left a.square (sq_nonneg h)]

lemma Expansion.bound (a : Expansion U T J h m) (h₀ : 0 ≤ h) (h₁ : h ≤ 1) :
    ‖U‖ ≤ h * (3*m) := by
  have hm := (norm_nonneg _).trans a.linear
  refine (norm_le_norm_sub_add U (h • T)).trans ?_
  rw [norm_smul,Real.norm_of_nonneg h₀]
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h₀ h₁ (by decide : 1 ≤ 2)) hm
  rw [pow_one] at he
  linarith only [he,a.error h₀ h₁,mul_le_mul_of_nonneg_left a.linear h₀]

lemma expansion_bounds (a : Expansion U T J h m) (b : Expansion V T K h m)
    (h₀ : 0 ≤ h) (h₁ : h ≤ 1) (hm : 3*m ≤ M) (hp : 1 ≤ M)
    (hA : ‖A‖ ≤ M) (hB : ‖B‖ ≤ M) : Bounds A B U V (h • T) h M := by
  have hh := (norm_nonneg _).trans a.linear
  have hu := mul_le_mul_of_nonneg_left hm h₀
  have hv := mul_le_mul_of_nonneg_left (by linarith only [hm,hh] : 2*m ≤ M) (sq_nonneg h)
  refine ⟨hp,h₀,hA,hB,(a.bound h₀ h₁).trans hu,(b.bound h₀ h₁).trans hu,?_,
    (a.error h₀ h₁).trans hv,(b.error h₀ h₁).trans hv⟩
  rw [norm_smul,Real.norm_of_nonneg h₀]
  exact mul_le_mul_of_nonneg_left (by linarith only [hm,hh,a.linear]) h₀

def firstVariation (e : Bool) (B T : R) := if e then sideTerm B T else bottomTerm B T

def predict (e : Bool) (h : ℝ) (B T J K : R) :=
  h • (B*T-T*B) + h^2 • quadratic B (firstVariation e B T) J K T

lemma commute_scales (e : Bool) (B T U V J K : R) (h : ℝ) :
    quadratic B (firstVariation e B (h • T)) U V (h • T) - predict e h B T J K =
      B * (V - h • T - h^2 • K) - (U - h • T - h^2 • J) * B := by
  have hd : firstVariation e B (h • T) = h • firstVariation e B T := by
    cases e <;> simp [firstVariation,sideTerm,bottomTerm]
  rw [hd]
  simp only [predict,quadratic,mul_sub,sub_mul,smul_mul_assoc,mul_smul_comm,smul_smul]
  module

theorem cubic_step [NormOneClass R]
    (a : Expansion U T J h m) (b : Expansion V T K h m)
    (h₀ : 0 ≤ h) (h₁ : h ≤ 1) (hm : 3*m ≤ M) (hp : 1 ≤ M)
    (hA : ‖A‖ ≤ M) (hB : ‖B‖ ≤ M) (e : Bool)
    (he : A-B = if e then -((1-A)*V*B) else A*V*(1-B)) :
    ‖increment A U V - predict e h B T J K‖ ≤ 40*h^3*M^6 := by
  have H := expansion_bounds a b h₀ h₁ hm hp hA hB
  have hd : Variation A B (firstVariation e B (h • T)) h M := by
    cases e
    · exact H.bottom he
    exact H.side he
  refine (norm_sub_le_norm_sub_add_norm_sub _ (quadratic B (firstVariation e B (h • T)) U V
    (h • T)) _).trans ?_
  rw [commute_scales]
  have hB' := (norm_nonneg _).trans hB
  have hV := (norm_mul_le B _).trans (mul_le_mul hB b.cubic (norm_nonneg _) hB')
  have hU := (norm_mul_le _ B).trans (mul_le_mul a.cubic hB (norm_nonneg _)
    ((norm_nonneg _).trans a.cubic))
  refine (add_le_add (variation_error H hd) ((norm_sub_le _ _).trans (add_le_add hV hU))).trans ?_
  have hb : m*M ≤ M^6 := calc
    _ ≤ M*M := mul_le_mul_of_nonneg_right (by linarith) hB'
    _ = M^2 := (sq M).symm
    _ ≤ M^6 := pow_le_pow_right₀ hp (by decide)
  linarith only [mul_le_mul_of_nonneg_left hb (pow_nonneg h₀ 3)]

end Kpz.Profile.UniformColour.Certificate.Square.Cauchy
