module

public import Mbl.Jacobi.Hermite
public import Mathlib.Analysis.Polynomial.MahlerMeasure

/-!
# Testing a product at many nodes

A different witness point is allowed for each factor. Mahler measure
turns these witnesses into a lower bound for the whole product, and
Hermite interpolation detects it by a Taylor coefficient at one node.
-/

@[expose] public section
noncomputable section

open Finset Polynomial

namespace Mbl.Jacobi.Hermite

variable {p : ℝ[X]} {d : ℕ} {a M r : ℝ}

lemma Bound.mahler (hp : Bound p r) (hd : p.natDegree < d) :
    p.mapMahlerMeasure Complex.ofRealHom ≤ d * r := by
  refine (p.mapMahlerMeasure_le_sum_norm_coeff Complex.ofRealHom Complex.isometry_ofReal).trans ?_
  rw [sum_over_range' _ (fun _ => norm_zero) d hd]
  calc
    _ ≤ ∑ _i ∈ range d, r := sum_le_sum fun i _ => (Real.norm_eq_abs _).le.trans (hp i)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

lemma eval_le_mahler (ha : |a| ≤ M) (hd : p.natDegree ≤ d) :
    |p.eval a| ≤ (1 + M)^d * p.mapMahlerMeasure Complex.ofRealHom := by
  have hM := (abs_nonneg _).trans ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (le_add_of_nonneg_right hM) hd)
    (p.mapMahlerMeasure_nonneg Complex.ofRealHom))
  rw [eval_eq_sum_range, add_comm 1, add_pow, Finset.sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro j _
  have hc := norm_coeff_le_choose_mul_mapMahlerMeasure
    Complex.ofRealHom Complex.isometry_ofReal j p
  rw [Real.norm_eq_abs] at hc
  rw [abs_mul, abs_pow, one_pow, mul_one]
  refine (mul_le_mul hc (pow_le_pow_left₀ (abs_nonneg _) ha j) (by positivity)
    ((abs_nonneg _).trans hc)).trans_eq ?_
  ring

variable {ν ι : Type*} {s : Finset ν} {f : ν → ℝ[X]} {b : ℝ}

lemma lower_product (hb : 0 ≤ b)
    (hd : ∀ i ∈ s, (f i).natDegree ≤ d)
    (hf : ∀ i ∈ s, ∃ x : ℝ, |x| ≤ M ∧ 1 ≤ b * |(f i).eval x|) :
    1 ≤ (b * (1 + M)^d)^s.card * (∏ i ∈ s, f i).mapMahlerMeasure Complex.ofRealHom := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [card_empty, pow_zero, prod_empty, mapMahlerMeasure_one, one_mul, le_refl]
  | @insert i s hi ih =>
    obtain ⟨x, hx, hv⟩ := hf i (mem_insert_self ..)
    have hl : 1 ≤ b * (1 + M)^d * (f i).mapMahlerMeasure Complex.ofRealHom := by
      rw [mul_assoc]
      exact hv.trans (mul_le_mul_of_nonneg_left
        (eval_le_mahler hx (hd i (mem_insert_self ..))) hb)
    have ht := ih (fun j hj => hd j (mem_insert_of_mem hj))
      (fun j hj => hf j (mem_insert_of_mem hj))
    rw [card_insert_of_notMem hi, prod_insert hi, pow_succ', mapMahlerMeasure_mul, mul_mul_mul_comm]
    exact one_le_mul_of_one_le_of_one_le hl ht

variable [Fintype ι] [DecidableEq ι] {e : ι → ℝ} {L : ℝ} {k : ℕ}

/-- The cost of testing a product of m polynomials of degree at most d
at n nodes, using k Taylor coefficients at each node. -/
def testCost (m d n k : ℕ) (M L b : ℝ) : ℝ :=
  (b * (1 + M)^d)^m * (k * n * loss n k M L)

/-- Small Taylor coefficients of the product at every node are
incompatible with a separate lower bound for each factor. -/
theorem product_test (h : Separated e M L) (hk : 0 < k) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hd : ∀ i ∈ s, (f i).natDegree ≤ d)
    (ht : (∏ i ∈ s, f i).natDegree < k * Fintype.card ι)
    (hf : ∀ i ∈ s, ∃ x : ℝ, |x| ≤ M ∧ 1 ≤ b * |(f i).eval x|)
    (hp : ∀ i, Early (taylor (e i) (∏ a ∈ s, f a)) k r) :
    1 ≤ testCost s.card d (Fintype.card ι) k M L b * r := by
  have hM := h.radius
  have hh := (interpolation h hk hr ht hp).mahler ht
  rw [Nat.cast_mul] at hh
  exact (lower_product hb hd hf).trans ((mul_le_mul_of_nonneg_left hh
    (by positivity)).trans_eq (by unfold testCost; ring))

end Mbl.Jacobi.Hermite
