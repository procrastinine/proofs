import Kpz.Headline.TraceGreenInterval

/-!
# Comparing a displacement with a derivative

Beyond twenty times the displacement the second-order estimate
makes each width contribute an inverse width. The logarithm depends
only on the ratio of the two cutoffs.
-/

noncomputable section

open Real Set Filter MeasureTheory
namespace Kpz.Headline.Static.Comparison.Green
open Kpz.Profile.Scatter.Cell Kpz.Profile.Cut.Jet

variable {d n : ℕ} {E M L : ℝ} {p : Response d}

private def closePart (M E : ℝ) (n : ℕ) :=
  if n ∈ Finset.range ⌊20*M⌋₊ then 2400*E*M else 0

private lemma close_nonneg (hm : 0 < M) (he : 0 ≤ E) (n : ℕ) :
    0 ≤ closePart M E n := by
  unfold closePart
  split <;> positivity

private lemma close_sum (hm : 0 < M) (he : 0 ≤ E) (m : ℕ) :
    ∑ n ∈ Finset.range m, closePart M E n ≤ 48000*E*M^2 := by
  unfold closePart
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have h : ((Finset.range m).filter (· ∈ Finset.range ⌊20*M⌋₊)).card ≤ ⌊20*M⌋₊ :=
    (Finset.card_le_card (show (Finset.range m).filter (· ∈ Finset.range ⌊20*M⌋₊) ⊆
      Finset.range ⌊20*M⌋₊ from fun _ hn => (Finset.mem_filter.mp hn).2)).trans_eq
        (Finset.card_range _)
  exact (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity : 0 ≤ 20*M)))
    (by positivity : 0 ≤ 2400*E*M)).trans_eq (by ring)

private def increment (M : ℝ) (n : ℕ) :=
  log (M+↑(n+1)) - log (M+n)

private lemma increment_nonneg (hm : 0 < M) (n : ℕ) : 0 ≤ increment M n :=
  sub_nonneg.mpr (Real.log_le_log (by positivity) (by push_cast; linarith))

private lemma width_le_increment (hm : 0 < M) (hn : 20*M ≤ (n:ℝ)+1) :
    364/((n:ℝ)+1) ≤ 390*increment M n := by
  have h₁ : 0 < M+(n:ℝ) := by positivity
  have h₂ : 0 < M+(n:ℝ)+1 := by positivity
  have h₃ : 1/(M+(n:ℝ)+1) ≤ increment M n := by
    have hq := Real.one_sub_inv_le_log_of_pos (div_pos h₂ h₁)
    rw [Real.log_div h₂.ne' h₁.ne',inv_div] at hq
    rw [increment,Nat.cast_succ,←add_assoc]
    exact (le_of_eq (by field_simp; ring)).trans hq
  apply le_trans _ (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 390))
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) h₂]
  linarith

private lemma increment_sum (hm : 0 < M) (hl : M ≤ L) :
    ∑ n ∈ Finset.range ⌊3*L⌋₊, increment M n ≤ log (4*L/M) := by
  unfold increment
  rw [Finset.sum_range_sub (fun n => log (M+(n:ℝ))),Nat.cast_zero,add_zero,
    ← Real.log_div (by positivity) hm.ne']
  apply Real.log_le_log (by positivity)
  have hL := Nat.floor_le (show 0 ≤ 3*L by linarith)
  exact div_le_div_of_nonneg_right (by linarith) hm.le

theorem Controlled.secant (hd : 2 ≤ d) (C : Cutoff)
    (hm : 100*(d:ℝ) ≤ M) (hl : M ≤ L) (he : 0 ≤ E) (hf : Controlled p M L E) :
    |((testedFlux (move p M) C 0 M-testedFlux (move p M) C 0 L)-
       (testedFlux p C 0 M-testedFlux p C 0 L))-
      M*(testedFlux p C 1 M-testedFlux p C 1 L)| ≤
      (48000+390*log (4*L/M))*E*M^2 := by
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd₀ : 0 < (d:ℝ) := by linarith
  have hm' : 4 ≤ M := by linarith
  have hm₀ : 0 < M := by linarith
  rw [flux_sub _ hd C 0 hm' hl,flux_sub _ hd C 0 hm' hl,flux_sub _ hd C 1 hm' hl,
    Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  have h₁ (n : ℕ) :
      (mask C L n-mask C M n)*layer (move p M) 0 n -
      (mask C L n-mask C M n)*layer p 0 n - M*((mask C L n-mask C M n)*layer p 1 n) =
      (mask C L n-mask C M n)*difference p M n := by unfold difference; ring
  simp_rw [h₁]
  let g := fun n => closePart M E n + (390*E*M^2)*increment M n
  have h₂ (n : ℕ) : 0 ≤ (390*E*M^2)*increment M n :=
    mul_nonneg (by positivity) (increment_nonneg hm₀ n)
  refine (masked_sum C hm' hl _ (g := g) (fun n => add_nonneg
    (close_nonneg hm₀ he n) (h₂ n)) ?_).trans ?_
  · intro n hn hu
    have h₃ := hf n hn hu
    by_cases h : (n:ℝ)+1 ≤ 20*M
    · apply le_add_of_le_of_nonneg _ (h₂ n)
      have hg : n ∈ Finset.range ⌊20*M⌋₊ :=
        Finset.mem_range.mpr (Nat.le_floor (by simpa using h : ((n+1:ℕ):ℝ) ≤ 20*M))
      rw [closePart,ite_eq_left hg]
      exact (h₃.near hd₀ (hm.trans hn) he hm₀.le hn).trans
        ((mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 120*E)).trans_eq (by ring))
    apply le_add_of_nonneg_of_le (close_nonneg hm₀ he n)
    apply (h₃.far hd₀ (hm.trans hn) he hm₀.le (by linarith)).trans
    have hw := width_le_increment hm₀ (le_of_not_ge h)
    simp only [div_eq_mul_inv] at hw ⊢
    linarith only [mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ E*M^2)]
  · unfold g
    rw [Finset.sum_add_distrib,←Finset.mul_sum]
    exact (add_le_add (close_sum hm₀ he _) (mul_le_mul_of_nonneg_left (increment_sum hm₀ hl)
      (by positivity : 0 ≤ 390*E*M^2))).trans_eq (by ring)

end Kpz.Headline.Static.Comparison.Green
