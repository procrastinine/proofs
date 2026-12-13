module

public import Mbl.Jacobi.PoleExpansion

/-!
# Quantitative estimates at a node

At a node where the amplitude is small, the principal parts give two
small coefficients for every possible weight. At a node where the
amplitude is large, a moment test gives all the required coefficients
for one weight.
-/

@[expose] public section
noncomputable section

open Finset Polynomial

namespace Mbl.Jacobi.Hermite

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e d A B u : ι → ℝ} {s : Finset ℝ}
    {M L R a t : ℝ} {k : ℕ}

/-- Upper bounds for the coefficients of the double and simple poles.
Both vanish at least linearly with the amplitude u. -/
structure Controlled (d A B u : ι → ℝ) (s : Finset ℝ) (R : ℝ) : Prop where
  radius : 0 ≤ R
  norm : ∀ i, |u i| ≤ 1
  first : ∀ i, |A i| ≤ R * |u i|
  second : ∀ i, |B i| ≤ R * |u i|
  alphabet : ∀ i, d i ∈ s
  span : ∀ i, ∀ a ∈ s, |d i - a| ≤ R

def termCost (n : ℕ) (M R : ℝ) := (1 + 2*M) ^ (2*n) * (R ^ 2 * (2 + 2*M))

def nodeCost (n k : ℕ) (M R : ℝ) :=
  (n + 1) * termCost n M R + k * (1 + 2*M) ^ (2*n)

lemma nodeCost_nonneg (n k : ℕ) (hM : 0 ≤ M) (R : ℝ) : 0 ≤ nodeCost n k M R := by
  unfold nodeCost termCost
  positivity

lemma Controlled.term_bound (g : Controlled d A B u s R) (h : Separated e M L)
    (ha : a ∈ s) (i j : ι) :
    Bound (taylor (e i) (term e d A B a j)) (termCost (Fintype.card ι) M R * |u j|) := by
  have hM := h.radius
  have hR := g.radius
  have hz : |e j - e i| ≤ 2*M :=
    (abs_sub ..).trans ((add_le_add (h.inside j) (h.inside i)).trans_eq (two_mul _).symm)
  have ht : taylor (e i) (X - C (e j)) = X - C (e j - e i) := by
    rw [map_sub, map_sub, taylor_X, taylor_C]
    abel
  have hc : Bound (C (d j - a) * (C (A j) + C (B j) * (X - C (e j - e i))))
      (R ^ 2 * (2 + 2*M) * |u j|) := by
    rw [mul_comm (C (B j))]
    have hb := (Bound.constant (g.first j)).add ((Bound.constant (g.second j)).linear hz)
    intro m
    rw [coeff_C_mul, abs_mul]
    exact (mul_le_mul (g.span j a ha) (hb m) (abs_nonneg _) hR).trans_eq (by ring)
  rw [term, taylor_mul, taylor_mul, taylor_C, map_add, taylor_C, taylor_mul, taylor_C, ht]
  have hh := hc.product_shift (s := univ.erase j) (fun l _ => h.inside l) (h.inside i) 2
  rw [termCost, mul_assoc]
  exact hh.mono (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left _ (card_le_univ _))) hc.nonneg)

lemma Controlled.numerator_bound (g : Controlled d A B u s R) (h : Separated e M L)
    (ha : a ∈ s) (i : ι) (k : ℕ) :
    Bound (taylor (e i) (numerator e d A B a)) (nodeCost (Fintype.card ι) k M R) := by
  have hM := h.radius
  have ht : 0 ≤ termCost (Fintype.card ι) M R := by unfold termCost; positivity
  have hs (j : ι) : Bound (taylor (e i) (term e d A B a j))
      (termCost (Fintype.card ι) M R) :=
    (g.term_bound h ha i j).mono (mul_le_of_le_one_right ht (g.norm j))
  rw [numerator, map_sum]
  refine (Bound.sum (s := univ) fun j _ => hs j).mono ?_
  rw [card_univ, nodeCost]
  exact le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ht) (by positivity)

lemma Controlled.small_node (g : Controlled d A B u s R) (h : Separated e M L)
    (ha : a ∈ s) {i : ι} (hi : |u i| ≤ t) (k : ℕ) :
    Early (taylor (e i) (numerator e d A B a)) 2 (nodeCost (Fintype.card ι) k M R * t) := by
  have hM := h.radius
  have ht : 0 ≤ termCost (Fintype.card ι) M R := by unfold termCost; positivity
  have hc : termCost (Fintype.card ι) M R ≤ nodeCost (Fintype.card ι) k M R :=
    le_add_of_le_of_nonneg (le_mul_of_one_le_left ht (le_add_of_nonneg_left (by positivity)))
      (by positivity)
  intro j hj
  rw [numerator_low _ _ _ _ _ _ hj]
  exact (g.term_bound h ha i i j).trans
    (mul_le_mul hc hi (abs_nonneg _) (nodeCost_nonneg _ _ hM _))

/-- The weighted moment test, indexed from zero. For a double pole
and an alphabet of size m the test uses k = 2m − 2 moments. -/
def MomentBound (e d A B u : ι → ℝ) (k : ℕ) (t : ℝ) : Prop :=
  ∀ i, ∀ j < k, |u i| ^ (2*j+1) * |moment e d A B i j| ≤ t ^ (2*k)

lemma MomentBound.large_node (hm : MomentBound e d A B u k t)
    (h : Separated e M L) (ht : 0 ≤ t) (ht' : t ≤ 1) {i : ι} (hi : t < |u i|) (R : ℝ) :
    Early (taylor (e i) (numerator e d A B (d i))) (k+2)
      (nodeCost (Fintype.card ι) k M R * t) := by
  have hM := h.radius
  have hp (j : ℕ) (hj : j < k) : |moment e d A B i j| ≤ t := by
    refine le_of_mul_le_mul_left ((hm i j hj).trans ?_) (pow_pos (ht.trans_lt hi) _)
    calc
      _ ≤ t ^ (2*j+1+1) := pow_le_pow_of_le_one ht ht' (by omega)
      _ ≤ _ := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hi.le _) ht
  refine (moments_bound h hp).mono ?_
  rw [← mul_assoc, nodeCost]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by unfold termCost; positivity)) ht


/-- Every possible local weight is represented among the factors.
Products therefore preserve a small coefficient up to the full pole
order of the product, even when the pole at a node is very weak. -/
theorem MomentBound.product (hm : MomentBound e d A B u k t)
    (h : Separated e M L) (g : Controlled d A B u s R)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hk : k + 2 = 2 * s.card) (i : ι) :
    Early (taylor (e i) (∏ a ∈ s, numerator e d A B a)) (k+2)
      ((((k+2 : ℕ) : ℝ) * nodeCost (Fintype.card ι) k M R) ^ s.card * t) := by
  have hb := nodeCost_nonneg (Fintype.card ι) k h.radius R
  have hf : ∀ a ∈ s, Early (taylor (e i) (numerator e d A B a)) (k+2)
      (nodeCost (Fintype.card ι) k M R) := fun _ ha => (g.numerator_bound h ha i k).early _
  rw [← taylorAlgHom_apply, map_prod]
  simp only [taylorAlgHom_apply]
  rcases le_or_gt |u i| t with hu | hu
  · have hh := Early.prod_low (r := fun _ => 2) hb ht hf fun _ ha => g.small_node h ha hu k
    rw [sum_const, smul_eq_mul, mul_comm s.card, ← hk, min_self] at hh
    exact hh
  · let r (a : ℝ) := if a = d i then k+2 else 0
    have hl : ∀ a ∈ s, Early (taylor (e i) (numerator e d A B a)) (r a)
        (nodeCost (Fintype.card ι) k M R * t) := by
      intro a _
      by_cases ha : a = d i
      · subst a
        simpa only [r, ite_true] using hm.large_node h ht ht' hu R
      · simp [r, ha, Early]
    have hh := Early.prod_low hb ht hf hl
    have hr : (∑ a ∈ s, r a) = k + 2 := by simp [r, g.alphabet i]
    rw [hr, min_self] at hh
    exact hh

end Mbl.Jacobi.Hermite
