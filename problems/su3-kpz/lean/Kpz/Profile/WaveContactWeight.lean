module

public import Kpz.Profile.WaveIncrementScale

/-!
# The change of the innovation weight for a long row

At widths at least the number of colours, both half-widths are
bounded by the smaller width. This keeps the cost of the multiplier
uniform across all allowed heights.
-/

@[expose] public section
noncomputable section

open Real

namespace Kpz.Profile.Cut.Contact

open Increment

variable {a b s t u v d B E : ℝ}

lemma weight_long (hs : 0 ≤ s) (hr : 0 ≤ s+a) (hr' : s+a ≤ t+b)
    (ht : t+b ≤ 2*s) (u v : ℝ) :
    let U := s+max |u| |v|
    let δ := (t+b)-(s+a)+|u-v|
    weight a s u + weight b t v ≤ 4*U^2 ∧
      (weight a s u - weight b t v)^2 ≤ 4*U^2*δ^2 := by
  intro U δ
  have hU : s ≤ U := le_add_of_nonneg_right (le_max_of_le_left (abs_nonneg _))
  have hu : |u| ≤ U := (le_max_left _ _).trans (le_add_of_nonneg_left hs)
  have hv : |v| ≤ U := (le_max_right _ _).trans (le_add_of_nonneg_left hs)
  have hw : 0 ≤ (s+a)/2 := by linarith
  have hy : (s+a)/2 ≤ (t+b)/2 := by linarith
  have hz : (t+b)/2 ≤ U := by linarith
  constructor
  · unfold weight
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) hu 2
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) hv 2
    rw [sq_abs] at h₁ h₂
    linarith only [h₁,h₂,pow_le_pow_left₀ hw (hy.trans hz) 2,
      pow_le_pow_left₀ (hw.trans hy) hz 2]
  have h₁ : |u^2 - v^2| ≤ 2*U*|u-v| := by
    rw [sq_sub_sq,abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
      (by linarith only [hu,hv])) (abs_nonneg _)
  have h₂ : |((s+a)/2)^2 - ((t+b)/2)^2| ≤ 2*U*((t+b)-(s+a)) := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (by linarith : 0 ≤ (s+a)/2+(t+b)/2),
      abs_of_nonpos (sub_nonpos.mpr hy)]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  rw [show (4:ℝ) = 2^2 by norm_num,← mul_pow,← mul_pow,← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _) _ _
  rw [weight,weight,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by unfold δ; ring))

lemma multiplier_long (hs : 0 ≤ s) (hr : 0 ≤ s+a) (hr' : s+a ≤ t+b)
    (ht : t+b ≤ 2*s) (hd : 0 ≤ d) (hB : 64*d ≤ B) (hE : 0 ≤ E)
    (h : E ≤ B*((t+b)-(s+a)+|u-v|)^2) :
    24*π*(weight a s u + weight b t v)*E +
        72*π*(2*d)*(weight a s u - weight b t v)^2 ≤
      500*B*(s+max |u| |v|)^2*((t+b)-(s+a)+|u-v|)^2 := by
  obtain ⟨h₁,h₂⟩ := weight_long hs hr hr' ht u v
  have h₃ : 0 ≤ B := by linarith
  have h₄ : 2*d ≤ B/32 := by linarith
  let U := s + max |u| |v|
  let δ := (t+b)-(s+a)+|u-v|
  calc
    _ ≤ 24*4*(4*U^2)*(B*δ^2) + 72*4*(B/32)*(4*U^2*δ^2) := by
      have hp := Real.pi_lt_four.le
      have hw : 0 ≤ weight a s u + weight b t v := by unfold weight; positivity
      gcongr
    _ = 420*B*U^2*δ^2 := by ring
    _ ≤ _ := by gcongr; norm_num

end Kpz.Profile.Cut.Contact
