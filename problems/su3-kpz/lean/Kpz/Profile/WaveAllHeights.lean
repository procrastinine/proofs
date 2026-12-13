import Kpz.Profile.WaveFresh
import Kpz.Profile.WaveRows

/-!
# Uniform localization for a rectangular family

For a rectangle of height a and positive width s the zero-rapidity
square is W = (s+a)²/4. Substituting this value in the Casimir estimate
gives a common length bound for all heights between 1 and d. It requires
no information about the irreducible decomposition of the auxiliary
endomorphisms.
-/
noncomputable section
open Matrix Real
open scoped Kronecker
namespace Kpz.Profile.Casimir

open Kpz.CurrentBound Kpz.LaxFamily Kpz.Rows Kpz.Rows.Gate Kpz.Lax

def lengthConstant (d : ℕ) : ℝ := 4*(1+24*(d:ℝ)^5*((d:ℝ)^5+4))

lemma lengthConstant_one (d : ℕ) : 1 ≤ lengthConstant d := by
  unfold lengthConstant
  linarith only [show 0 ≤ 24*(d:ℝ)^5*((d:ℝ)^5+4) by positivity]

variable {α : Type} [Fintype α] [DecidableEq α]
variable {N d a s : ℕ} {S : Kpz.LaxFamily.Setting N d}
variable {A : Rep S.𝔤 α} {c₀ W : ℝ}

lemma rectangle_width (ha : 1 ≤ a) (ha' : a ≤ d) :
    W0 s ≤ (((s:ℝ)+a)/2)^2 ∧ (((s:ℝ)+a)/2)^2 ≤ (d:ℝ)^2*((s:ℝ)+1)^2 := by
  have h₁ : 1 ≤ (a:ℝ) := by exact_mod_cast ha
  have h₂ : (a:ℝ) ≤ d := by exact_mod_cast ha'
  have h₃ := h₁.trans h₂
  constructor
  · rw [W0,div_pow,show (2:ℝ)^2=4 by norm_num]
    gcongr
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by
    nlinarith [Nat.cast_nonneg (α := ℝ) s]) _

lemma scale_estimate (hs : 1 ≤ s) (hw : 0 < W) (hb : W ≤ (d:ℝ)^2*((s:ℝ)+1)^2) :
    4*potentialScale d W ≤ lengthConstant d * Lsec s := by
  have h₁ : 1 ≤ log (2+s) := by
    have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
    exact (le_log_iff_exp_le (by positivity)).mpr (by linarith [exp_one_lt_d9])
  have h₂ : log (1+(d:ℝ)*W^2) ≤ ((d:ℝ)^5+4)*log (2+s) := by
    have he : 1+(d:ℝ)*W^2 ≤ (1+(d:ℝ)^5)*(2+s)^4 := by
      have h₃ : ((s:ℝ)+1)^4 ≤ (2+s)^4 := pow_le_pow_left₀ (by positivity) (by linarith) _
      have h₄ : 1 ≤ (2+(s:ℝ))^4 := one_le_pow₀ (by linarith [(Nat.cast_nonneg (α := ℝ) s)])
      nlinarith only [h₄,mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (d:ℝ)^5),
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le hb 2) (Nat.cast_nonneg (α := ℝ) d)]
    refine (log_le_log (by positivity) he).trans ?_
    rw [log_mul (by positivity) (by positivity),log_pow]
    push_cast
    linarith only [log_le_sub_one_of_pos (by positivity : 0 < 1+(d:ℝ)^5),
      mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (d:ℝ)^5)]
  have h₃ : 0 ≤ log (1+(d:ℝ)*W^2) := log_nonneg (le_add_of_nonneg_right (by positivity))
  have h₄ := one_le_Lsec hs
  unfold potentialScale logPotential lengthConstant Lsec
  unfold Lsec at h₄
  linarith only [h₄,mul_le_mul_of_nonneg_left (mul_le_mul hb h₂ h₃ (by positivity))
    (by positivity : 0 ≤ 24*(d:ℝ)^3)]

lemma length_estimate (hs : 1 ≤ s) (h₁ : W0 s ≤ W) (h₂ : W ≤ (d:ℝ)^2*((s:ℝ)+1)^2)
    (u : ℝ) :
    1 / (decrease d W u / 2) ≤ lengthConstant d * rowSpan s u := by
  have hs₀ := W0_pos s
  have hw := hs₀.trans_le h₁
  have he : 1 / (decrease d W u / 2) = 4*potentialScale d W*(1+u^2/W)^2 := by
    unfold decrease rapidityRatio
    field_simp
    ring
  rw [he,rowSpan,← mul_assoc]
  exact mul_le_mul (scale_estimate hs hw h₂)
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl
      (div_le_div_of_nonneg_left (sq_nonneg _) hs₀ h₁)) _) (sq_nonneg _)
    (mul_nonneg (zero_le_one.trans (lengthConstant_one d)) (Lsec_pos _).le)

variable [NeZero d] [Nonempty α] {G : Gate α d}

/-- The same rate applies to both orientations at every real argument.
The constant depends only on the defining dimension. -/
theorem rectangle_localization (hS : IsDefiningSU S) (ha : 1 ≤ a) (ha' : a ≤ d)
    (hs : 1 ≤ s) (hW : W = (((s:ℝ)+a)/2)^2)
    (hz : Zof A 2 c₀ * Zof A 2 c₀ = (W:ℂ) • 1)
    (u : ℝ) (hG : G.R = Rof A 2 c₀ W u) :
    TwoSidedRow G (lengthConstant d * rowSpan s u) := by
  subst W
  obtain ⟨h₁,h₂⟩ := rectangle_width (s := s) ha ha'
  have hw := (W0_pos s).trans_le h₁
  obtain ⟨hf,hb⟩ := real_absorption hS hw hz u hG
  exact twoSidedRow_of_absorption hf hb (half_pos (decrease_pos (d_one S) hw u)) zero_lt_one
    (length_estimate hs h₁ h₂ u)

end Kpz.Profile.Casimir
