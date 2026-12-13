module

public import Monitored.Patch

/-!
# Comparison at a matching, including partial matchings
-/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped Kronecker

namespace Monitored.Exclusion

variable {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ} {f : States α → ℝ} {p : α → ℝ}

def blend (m : ℕ) (p : α → ℝ) (s : Finset α) (i : α) :=
  if i ∈ s then refresh (slow m * p i) else swap (p i)

omit [Fintype α] in
theorem blend_safe (m : ℕ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, p i ≤ 1/4) (s : Finset α)
    (i : α) : Safe (blend m p s i) := by
  unfold blend
  split
  · exact refresh_safe (mul_nonneg (slow_pos _).le (hp _))
      ((mul_le_of_le_one_left (hp _) (slow_le _)).trans (hq i))
  · exact swap_safe (hp _) (hq _)

/-- Dummy pairs and uncovered bits may be included at zero exchange probability.
The bound on the size of a patch counts other pairs, including dummy pairs. -/
theorem matching (hf : YesNo f) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, p i ≤ 1/4)
    (ht : ∀ i, 0 < p i → HasPatch f i m) :
    score (productLaw (fun i => swap (p i))) f ≤
      score (productLaw (fun i => refresh (slow m * p i))) f := by
  suffices hall : ∀ s, score (productLaw (fun i => swap (p i))) f ≤
      score (productLaw (blend m p s)) f by
    have h : blend m p univ = fun i => refresh (slow m * p i) := by funext i; simp [blend]
    simpa only [h] using hall univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have h : blend m p ∅ = fun i => swap (p i) := by funext i; simp [blend]
    rw [h]
  | @insert i s hi ih =>
    have he : ∀ j, j ≠ i → blend m p s j = blend m p (insert i s) j :=
      fun j hj => by simp [blend,hj]
    apply ih.trans
    rcases (hp i).eq_or_lt with hz|hpos
    · apply le_of_eq
      have ha : blend m p s = blend m p (insert i s) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [blend,← hz,swap_zero]
        · exact he j hj
      rw [ha]
    · exact (ht i hpos).step hf hpos.le _ _ (by simp [blend,hi]) (by simp [blend])
        (blend_safe m hp hq s) he

def Uniform (M : Table Pair) := ∀ a, ∑ b, M a b = 1/4

theorem swap_uniform (z : ℝ) : Uniform (swap z) := by
  intro a
  simp [swap,sum_add_distrib]
  ring

theorem refresh_uniform (z : ℝ) : Uniform (refresh z) := by
  intro a
  simp [refresh,sum_add_distrib,Pair]
  ring

theorem product_uniform {M : α → Table Pair} (h : ∀ i, Uniform (M i)) (x : States α) :
    (∑ y, productLaw M x y) = (1/4)^Fintype.card α := by
  change (∑ y : States α, ∏ i, M i (x i) (y i)) = _
  rw [← Fintype.prod_sum (κ := fun _ => Pair) (fun i a => M i (x i) a)]
  simp only [fun i => h i (x i),prod_const,card_univ]

theorem product_center {M : α → Table Pair} (h : ∀ i, Uniform (M i)) (hs : ∀ i, Joint (M i))
    (g : States α → ℝ) (c : ℝ) :
    score (productLaw M) (g - fun _ => c) =
      score (productLaw M) g + c*c - (∑ x, (1/4)^Fintype.card α * (g x*c)) -
        (∑ x, (1/4)^Fintype.card α * (g x*c)) := by
  have hj := product_joint hs
  rw [score_sub,bil_symm hj.psd _ g]
  have hh : score (productLaw M) (fun _ => c) = c*c := by
    simp only [score,bil,← sum_mul,hj.mass,one_mul]
  rw [hh]
  simp only [bil,← sum_mul,product_uniform h]

theorem matching_centered (hf : YesNo f) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, p i ≤ 1/4)
    (ht : ∀ i, 0 < p i → HasPatch f i m) (c : ℝ) :
    score (productLaw (fun i => swap (p i))) (f - fun _ => c) ≤
      score (productLaw (fun i => refresh (slow m * p i))) (f - fun _ => c) := by
  have h (i : α) := (swap_safe (hp i) (hq i)).1
  have h' (i : α) := (refresh_safe (mul_nonneg (slow_pos m).le (hp i))
    ((mul_le_of_le_one_left (hp _) (slow_le m)).trans (hq i))).1
  rw [product_center (fun i => swap_uniform _) h,product_center (fun i => refresh_uniform _) h']
  gcongr
  exact matching hf hp hq ht

end Monitored.Exclusion
