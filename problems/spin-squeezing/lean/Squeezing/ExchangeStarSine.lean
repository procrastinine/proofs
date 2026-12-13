module

public import Squeezing.ExchangeStarResponse

@[expose] public section

/-!
# A seventh-order bound for the sine readout

The error of the sine polynomial follows from the same segment
estimate as the radial remainder. The constant one suffices throughout.
-/

noncomputable section
namespace Squeezing.ExchangeStar

private theorem next (f g : ℝ → ℝ) (k : ℕ) (hf : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, |g x| ≤ |x|^k) (z : ℝ) : |f z| ≤ |z|^(k+1) := by
  simpa only [one_mul] using step f g k (z := z) zero_le_one hf
    (fun x _ => hd x) (fun x _ => (hg x).trans_eq (one_mul _).symm)

private theorem sin₂ : ∀ x : ℝ, |1-Real.cos x| ≤ |x|^2 := by
  apply next (fun x => 1-Real.cos x) Real.sin 1 (by simp) _
    (fun x => by rw [pow_one]; exact Real.abs_sin_le_abs)
  intro x
  simpa only [neg_neg] using (Real.hasDerivAt_cos x).const_sub 1

private theorem sin₃ : ∀ x : ℝ, |x-Real.sin x| ≤ |x|^3 := by
  apply next (fun x => x-Real.sin x) (fun x => 1-Real.cos x) 2 (by simp) _ sin₂
  exact fun x => (hasDerivAt_id' x).sub (Real.hasDerivAt_sin x)

private theorem sin₄ : ∀ x : ℝ, |x^2/2-1+Real.cos x| ≤ |x|^4 := by
  apply next (fun x => x^2/2-1+Real.cos x) (fun x => x-Real.sin x) 3 (by simp) _ sin₃
  intro x
  convert ((((hasDerivAt_id' x).pow 2).div_const 2).sub_const 1).add
    (Real.hasDerivAt_cos x) using 1
  norm_num
  ring

private theorem sin₅ : ∀ x : ℝ, |x^3/6-x+Real.sin x| ≤ |x|^5 := by
  apply next (fun x => x^3/6-x+Real.sin x) (fun x => x^2/2-1+Real.cos x) 4 (by simp) _ sin₄
  intro x
  convert ((((hasDerivAt_id' x).pow 3).div_const 6).sub (hasDerivAt_id' x)).add
    (Real.hasDerivAt_sin x) using 1
  norm_num
  ring

private theorem sin₆ : ∀ x : ℝ, |x^4/24-x^2/2+1-Real.cos x| ≤ |x|^6 := by
  apply next (fun x => x^4/24-x^2/2+1-Real.cos x) (fun x => x^3/6-x+Real.sin x)
    5 (by simp) _ sin₅
  intro x
  have ht := hasDerivAt_id' x
  convert ((((ht.pow 4).div_const 24).sub ((ht.pow 2).div_const 2)).add_const 1).sub
    (Real.hasDerivAt_cos x) using 1
  norm_num
  ring

theorem sine_seven (z : ℝ) : |Real.sin z - (z-z^3/6+z^5/120)| ≤ |z|^7 := by
  rw [abs_sub_comm]
  apply next (fun x => x-x^3/6+x^5/120-Real.sin x) (fun x => x^4/24-x^2/2+1-Real.cos x)
    6 (by simp) _ sin₆
  intro x
  have ht := hasDerivAt_id' x
  convert ((ht.sub ((ht.pow 3).div_const 6)).add ((ht.pow 5).div_const 120)).sub
    (Real.hasDerivAt_sin x) using 1
  norm_num
  ring

end Squeezing.ExchangeStar
