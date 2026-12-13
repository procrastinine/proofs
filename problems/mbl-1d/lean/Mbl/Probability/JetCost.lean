module

public import Mbl.Probability.Response

/-!
# Rank estimates for arbitrary orders of perturbation

When differentiating a matrix element, each derivative can act on either
vector. Removing the terms from derivatives of the overlap produces one
further recurrence on ranks. Its bound below works at every order.
-/

@[expose] public section
noncomputable section

open Finset

namespace Mbl.Probability

namespace KernelRank

variable {𝕜 X : Type*} [RCLike 𝕜]

lemma pow {K : X → X → 𝕜} {n : ℕ} (h : KernelRank K n) (k : ℕ) :
    KernelRank (fun x y => K x y ^ k) (n ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (const (X := X) (1 : 𝕜))
  | succ k ih => simpa only [pow_succ] using ih.mul h

lemma sum {ι : Type*} {K : ι → X → X → 𝕜} (s : Finset ι) (n : ι → ℕ)
    (h : ∀ i ∈ s, KernelRank (K i) (n i)) :
    KernelRank (fun x y => ∑ i ∈ s, K i x y) (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨0, le_rfl, fun _ _ => 0, fun _ _ => 0, fun _ _ => by simp [dotProduct]⟩
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

end KernelRank

namespace Jet

/-- Rank bound for a mixed derivative of order k in dimension D. -/
def cost (D k : ℕ) : ℕ := k.factorial * 4 ^ k * D ^ (k + 1)

@[simp] lemma cost_zero (D : ℕ) : cost D 0 = D := by simp [cost]

private lemma geom (k : ℕ) :
    2 ^ k + ∑ l ∈ range (k + 1), 2 ^ l * 4 ^ (k - l) = 2 * 4 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ']
    simp only [pow_succ, Nat.succ_sub_succ_eq_sub, pow_zero, one_mul, Nat.sub_zero]
    have hf : ∑ l ∈ range (k + 1), 2 ^ l * 2 * 4 ^ (k - l) =
        2 * ∑ l ∈ range (k + 1), 2 ^ l * 4 ^ (k - l) := by
      rw [mul_sum]
      exact sum_congr rfl fun l _ => by ring
    rw [hf]
    omega

private lemma term_le (k l : ℕ) (hl : l ≤ k) :
    k.choose l * (k - l).factorial ≤ k.factorial := by
  calc
    _ ≤ k.choose l * l.factorial * (k - l).factorial :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ l.factorial_pos)
    _ = _ := Nat.choose_mul_factorial_mul_factorial hl

private lemma sum_cost (k : ℕ) :
    2 ^ k + ∑ l ∈ range (k + 1), k.choose l * (2 ^ l * ((k - l).factorial * 4 ^ (k - l))) ≤
      2 * (k.factorial * 4 ^ k) := by
  calc
    _ ≤ k.factorial * (2 ^ k + ∑ l ∈ range (k + 1), 2 ^ l * 4 ^ (k - l)) := by
      rw [mul_add, mul_sum]
      refine Nat.add_le_add (Nat.le_mul_of_pos_left _ k.factorial_pos) ?_
      refine sum_le_sum fun l hl => ?_
      have he := Nat.mul_le_mul_right (2 ^ l * 4 ^ (k - l))
        (term_le k l (Nat.le_of_lt_succ (mem_range.mp hl)))
      exact le_trans (by apply le_of_eq; ring) he
    _ = _ := by rw [geom]; ring

variable {α : Type*} [DecidableEq α]

private lemma subset_cost (S : Finset α) :
    2 ^ S.card + ∑ T ∈ S.powerset.erase ∅,
      2 ^ T.card * ((S.card - T.card).factorial * 4 ^ (S.card - T.card)) ≤
      S.card.factorial * 4 ^ S.card := by
  let f := fun l : ℕ => 2 ^ l * ((S.card - l).factorial * 4 ^ (S.card - l))
  have hs : 2 ^ S.card + ∑ T ∈ S.powerset, f T.card ≤
      2 * (S.card.factorial * 4 ^ S.card) := by
    rw [sum_powerset]
    simp only [sum_powersetCard _ _ f, smul_eq_mul]
    exact sum_cost S.card
  rw [← add_sum_erase _ _ (empty_mem_powerset S)] at hs
  simp only [f, card_empty, pow_zero, Nat.sub_zero, one_mul] at hs
  omega

lemma cost_bound (D : ℕ) (S : Finset α) :
    D ^ S.card * (2 ^ S.card * D) +
      ∑ T ∈ S.powerset.erase ∅,
        D ^ (T.card - 1) * (2 ^ T.card * D) * cost D (S \ T).card ≤ cost D S.card := by
  unfold cost
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right (D ^ (S.card + 1)) (subset_cost S))
  rw [add_mul, sum_mul]
  congr 1
  · rw [pow_succ]; ring
  · refine sum_congr rfl fun T hT => ?_
    obtain ⟨ht, hs⟩ := mem_erase.mp hT
    have hcard := card_pos.mpr (nonempty_iff_ne_empty.mpr ht)
    have hsub := mem_powerset.mp hs
    have hle := card_le_card hsub
    rw [card_sdiff_of_subset hsub, show S.card + 1 = (T.card - 1) + 1 +
      (S.card - T.card + 1) by omega, pow_add D (T.card - 1 + 1), pow_succ D (T.card - 1)]
    ring

end Jet

end Mbl.Probability
