module

public import Mbl.Jacobi.HermiteLocal
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Hermite interpolation with a product separation bound

For n distinct nodes, derivatives of orders less than k recover a
polynomial of degree less than k n. The coefficient estimate below uses
one product of separations per node. In particular, it does not raise
the inverse minimum spacing to a power proportional to the volume.
-/

@[expose] public section
noncomputable section

open Finset Polynomial Function

namespace Mbl.Jacobi.Hermite

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → ℝ} {M L r : ℝ} {k : ℕ}

/-- Product of the linear factors at all other nodes. -/
def punctured (e : ι → ℝ) (i : ι) : ℝ[X] :=
  ∏ j ∈ univ.erase i, (X - C (e j))

lemma punctured_eval (e : ι → ℝ) (i : ι) :
    (punctured e i).eval (e i) = ∏ j ∈ univ.erase i, (e i - e j) := by
  simp only [punctured, eval_prod, eval_sub, eval_X, eval_C]

lemma punctured_degree (e : ι → ℝ) (i : ι) :
    (punctured e i).natDegree + 1 = Fintype.card ι := by
  rw [punctured, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one]
  exact card_erase_add_one (mem_univ i)

lemma punctured_dvd (e : ι → ℝ) {i j : ι} (h : i ≠ j) : X - C (e i) ∣ punctured e j :=
  dvd_prod_of_mem (fun a => X - C (e a)) (mem_erase.mpr ⟨h, mem_univ _⟩)

/-- Nodes in a bounded window with a lower bound on the product of
distances from each node to the others. -/
structure Separated (e : ι → ℝ) (M L : ℝ) : Prop where
  radius : 0 ≤ M
  scale : 0 ≤ L
  inside : ∀ i, |e i| ≤ M
  mass : ∀ i, 1 ≤ L * |∏ j ∈ univ.erase i, (e i - e j)|

lemma Separated.injective (h : Separated e M L) : Injective e := by
  intro i j hij
  by_contra hne
  have h' := h.mass i
  rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm hne, mem_univ _⟩) (by rw [hij, sub_self]),
    abs_zero, mul_zero] at h'
  exact (not_le_of_gt zero_lt_one) h'

/-- This single parameter bounds both the low-order coefficients of
the local denominators and the reciprocal constant terms. -/
def localScale (n k : ℕ) (M L : ℝ) : ℝ := L ^ k + (1 + 2*M) ^ (k*n)

/-- A coefficient loss for order k at each of n nodes. -/
def loss (n k : ℕ) (M L : ℝ) : ℝ :=
  n * ((1 + M) ^ (k*n) * (k * ((1 + M) ^ k * divisionCost k (localScale n k M L) ^ k)))

lemma Separated.local_scale (h : Separated e M L) (k : ℕ) :
    0 ≤ localScale (Fintype.card ι) k M L := by
  have := h.radius
  have := h.scale
  unfold localScale
  positivity

lemma Separated.loss_nonneg (h : Separated e M L) (k : ℕ) :
    0 ≤ loss (Fintype.card ι) k M L := by
  have := h.radius
  have := (zero_le_one.trans (divisionCost_one k (h.local_scale k)))
  unfold loss
  positivity

lemma Separated.local_bound (h : Separated e M L) (k : ℕ) (i : ι) :
    Bound (taylor (e i) (punctured e i ^ k)) (localScale (Fintype.card ι) k M L) := by
  have hM := h.radius
  have hL := h.scale
  have hh := Bound.one.product_shift (s := univ.erase i) (fun j _ => h.inside j) (h.inside i) k
  rw [mul_one, mul_one] at hh
  refine hh.mono (le_add_of_nonneg_of_le (by positivity) (pow_le_pow_right₀
    (by linarith) (Nat.mul_le_mul_left _ ?_)))
  exact card_le_univ _

lemma Separated.local_lower (h : Separated e M L) (k : ℕ) (i : ι) :
    1 ≤ localScale (Fintype.card ι) k M L * |(taylor (e i) (punctured e i ^ k)).coeff 0| := by
  have hM := h.radius
  rw [taylor_coeff_zero, eval_pow, punctured_eval, abs_pow, localScale]
  refine (one_le_pow₀ (h.mass i) (n := k)).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)

private lemma recover {p : ℝ[X]} {b : ι → ℝ[X]} (he : Injective e)
    (hd : p.natDegree < k * Fintype.card ι) (hb : ∀ i, (b i).natDegree < k)
    (hm : ∀ i, X ^ k ∣ taylor (e i) p - taylor (e i) (punctured e i ^ k) * b i) :
    p = ∑ i, punctured e i ^ k * taylor (-e i) (b i) := by
  let f (i : ι) := punctured e i ^ k * taylor (-e i) (b i)
  have hdiv (i : ι) : (X - C (e i)) ^ k ∣ p - ∑ j, f j := by
    have ha : (X - C (e i)) ^ k ∣ p - f i := by
      have hg := map_dvd (taylorAlgHom (-e i)) (hm i)
      simpa only [taylorAlgHom_apply, taylor_pow, taylor_X, map_neg, ← sub_eq_add_neg, map_sub,
        taylor_mul, taylor_taylor, neg_add_cancel, taylor_zero, f] using hg
    have ht : (X - C (e i)) ^ k ∣ ∑ j ∈ univ.erase i, f j := by
      exact dvd_sum fun j hj =>
        dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (punctured_dvd e (mem_erase.mp hj).1.symm) k) _
    rw [sum_erase_eq_sub (mem_univ i)] at ht
    simpa only [sub_sub_sub_cancel_right] using dvd_sub ha ht
  have hs : (∏ i, (X - C (e i)) ^ k) ∣ p - ∑ j, f j :=
    Fintype.prod_dvd_of_coprime
      (fun _ _ hij => (pairwise_coprime_X_sub_C he hij).pow) hdiv
  have hf (i : ι) : (f i).natDegree < k * Fintype.card ι := by
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [natDegree_pow, natDegree_taylor, ← punctured_degree e i, Nat.mul_add, Nat.mul_one]
    exact Nat.add_lt_add_left (hb i) _
  have hsum : (∑ i, f i).natDegree ≤ k * Fintype.card ι - 1 :=
    natDegree_sum_le_of_forall_le _ _ fun i _ => Nat.le_sub_one_of_lt (hf i)
  apply sub_eq_zero.mp
  by_contra hz
  have hp := natDegree_le_of_dvd hs hz
  rw [prod_pow, natDegree_pow, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)] at hp
  simp only [natDegree_X_sub_C, sum_const, card_univ, smul_eq_mul, mul_one] at hp
  have hlt : (p - ∑ j, f j).natDegree < k * Fintype.card ι :=
    (natDegree_sub_le ..).trans_lt (max_lt hd (by omega))
  exact (not_lt_of_ge hp) hlt

/-- Recover all coefficients from k Taylor coefficients at each node. -/
theorem interpolation (h : Separated e M L) {p : ℝ[X]}
    (hk : 0 < k) (hr : 0 ≤ r) (hd : p.natDegree < k * Fintype.card ι)
    (hp : ∀ i, Early (taylor (e i) p) k r) :
    Bound p (loss (Fintype.card ι) k M L * r) := by
  choose b hb hsize hm using fun i => solve hk hr (h.local_scale k) (hp i)
    ((h.local_bound k i).early k) (h.local_lower k i)
  rw [recover h.injective hd hb hm]
  have hM := h.radius
  let w := k * ((1 + M) ^ k * (r * divisionCost k (localScale (Fintype.card ι) k M L) ^ k))
  have hshift (i : ι) : Bound (taylor (-e i) (b i)) w := (hsize i).shift (h.inside i) (hb i)
  have hw (i : ι) : Bound (punctured e i ^ k * taylor (-e i) (b i))
      ((1+M) ^ (k*Fintype.card ι) * w) := by
    refine ((hshift i).product (s := univ.erase i) (fun j _ => h.inside j) k).mono ?_
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left _ (card_le_univ _)))
      (hshift i).nonneg
  refine (Bound.sum (s := univ) (fun i _ => hw i)).mono ?_
  rw [card_univ]
  unfold loss w
  exact le_of_eq (by ring)

end Mbl.Jacobi.Hermite
