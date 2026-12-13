import Gacs.SpatialPCA
import Gacs.BinaryRate

/-!
# A storage lifetime bound from local readability and spatial information

The decoder may change with time. The count controls all observations
at which the spatial mutual information across the chosen cut is small.
A uniform bound on that information gives the special case in which
every time is counted.
-/

noncomputable section
namespace Gacs.Erasure

open Finset Real

theorem Bits.rate_pos {a : ℝ} (ha : 0 < a) (ha' : a < 1/2) : 0 < rate a := by
  have aux (x : ℝ) (hx : 0 < x) (he : 2*x ≠ 1) :
      x*(-log 2-log x) < 1/2 - x := by
    have h := log_lt_sub_one_of_pos (show 0 < (2*x)⁻¹ by positivity) (fun e => he (inv_eq_one.mp e))
    rw [log_inv,log_mul (by norm_num) hx.ne'] at h
    have hh := mul_lt_mul_of_pos_left h hx
    rw [mul_sub, show x*(2*x)⁻¹ = 1/2 by field_simp] at hh
    linarith
  have h₁ := aux a ha (by linarith)
  have h₂ := aux (1-a) (by linarith) (by linarith)
  unfold rate
  linarith

theorem small_count (L M : ℝ) (S : Finset ℕ) (read cost : ℕ → ℝ)
    (h : ∀ t ∈ S, L ≤ read t) :
    ((S.filter fun t => cost t ≤ M).card : ℝ)*(L-M) ≤
      ∑ t ∈ S, max (read t - cost t) 0 := by
  let B := S.filter fun t => cost t ≤ M
  calc
    _ = ∑ _ ∈ B, (L-M) := by simp [B,mul_sub]
    _ ≤ ∑ t ∈ B, max (read t - cost t) 0 := by
      apply sum_le_sum
      intro t ht
      obtain ⟨hs,hm⟩ := mem_filter.mp ht
      exact le_max_of_le_left (sub_le_sub (h t hs) hm)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => le_max_right _ _

namespace Incidence

variable {I D A J : Type*} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J]
  {σ : D → Equiv.Perm I} {P : (I → A) → I → A → ℝ} {ε r a : ℝ}

def cost (p : (J → Bool) → (I → A) → ℝ) (z : A) (B : Finset I) :=
  spatial (mix Bits.fair p) (mask z B) (mask z Bᶜ)

/-- The count times the missing information and the erasure probability
is bounded by the entropy of the original string. -/
theorem Positive.rare (H₀ : Positive σ P ε) (hr : 0 ≤ r) (hr' : r < 1)
    (hε : (Fintype.card D : ℝ)*r ≤ ε) (z : A) (B : ℕ → Finset I) (T k : ℕ)
    (hk : ∀ t < T, (B t).card = k)
    (p : ℕ → (J → Bool) → (I → A) → ℝ) (h : Stochastic (p 0))
    (update : ∀ t, p (t+1) = after (p t) (Incidence.parallel P))
    (d : ℕ → (I → A) → J → Bool) (ha : 0 < a) (ha' : a ≤ 1/2)
    (err : ∀ t < T, ∀ j, Bits.error (observe (p t) (mask z (B t))) (d t) j ≤ a)
    (M : ℝ) :
    (r^Fintype.card D)^k *
      (((range T).filter fun t => cost (p t) z (B t) ≤ M).card *
       ((Fintype.card J : ℝ)*Bits.rate a - M)) ≤ (Fintype.card J : ℝ)*log 2 := by
  have ht (t : ℕ) : Stochastic (p t) := by
    induction t with
    | zero => exact h
    | succ t ih =>
      rw [update]
      exact ih.after H₀.parallel
  have hs := H₀.storage hr hr' hε z B T k hk p (Bits.fair_ensemble h) update
  rw [Bits.fair_entropy] at hs
  have hc := small_count ((Fintype.card J : ℝ)*Bits.rate a) M (range T)
    (fun t => information Bits.fair (observe (p t) (mask z (B t)))) (fun t => cost (p t) z (B t))
    (fun t hT => Bits.readable ((Bits.fair_ensemble (ht t)).observe _).prob (d t) ha ha'
      (err t (mem_range.mp hT)))
  exact (mul_le_mul_of_nonneg_left hc (pow_nonneg (pow_nonneg hr _) _)).trans hs

theorem Positive.lifetime (H₀ : Positive σ P ε) (hr : 0 ≤ r) (hr' : r < 1)
    (hε : (Fintype.card D : ℝ)*r ≤ ε) (z : A) (B : ℕ → Finset I) (T k : ℕ)
    (hk : ∀ t < T, (B t).card = k)
    (p : ℕ → (J → Bool) → (I → A) → ℝ) (h : Stochastic (p 0))
    (update : ∀ t, p (t+1) = after (p t) (Incidence.parallel P))
    (d : ℕ → (I → A) → J → Bool) (ha : 0 < a) (ha' : a ≤ 1/2)
    (err : ∀ t < T, ∀ j, Bits.error (observe (p t) (mask z (B t))) (d t) j ≤ a)
    {M : ℝ} (area : ∀ t < T, cost (p t) z (B t) ≤ M) :
    (r^Fintype.card D)^k * (T * ((Fintype.card J : ℝ)*Bits.rate a - M)) ≤
      (Fintype.card J : ℝ)*log 2 := by
  have hb := H₀.rare hr hr' hε z B T k hk p h update d ha ha' err M
  rw [filter_true_of_mem (fun t ht => area t (mem_range.mp ht)),card_range] at hb
  exact hb

end Incidence
end Gacs.Erasure
