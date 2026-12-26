import Kpz.ThermalRegister.Grading
import Kpz.ThermalRegister.Renewal

/-!
# Survival through a product of correlated blocks

For a singleton we use a supersolution of the absorption equations.
Every other block is contractive within each grade. One common
choice of weights gives exponential decay in the number of
singletons with a polynomial prefactor, uniformly in the order in
which the blocks are encountered.
-/

noncomputable section

open Finset Real Kpz.ThermalState.Block

namespace Kpz.ThermalRegister

variable {ι : Type*} [Fintype ι] {W M t : ℝ} {D : ℕ}
    {G : Grading ι W D} {p : ℕ → ι → ι → ℝ}

/-- Transitions restricted to the nonscalar part. An index j means
a block of j+1 physical sites. For a single site the kernel and its
reversal have a common supersolution. -/
structure Blocks (G : Grading ι W D) (p : ℕ → ι → ι → ℝ) (M : ℝ) where
  rev : ℕ → ι → ι → ℝ
  admissible : ∀ j, G.Admissible (p j) (rev j)
  time : ι → ℝ
  lower : ∀ i, 1 ≤ time i
  upper : ∀ i, time i ≤ M
  size : 1 ≤ M
  hit : ∀ i, 1 + ∑ l, p 0 i l * time l ≤ time i
  revHit : ∀ i, 1 + ∑ l, rev 0 i l * time l ≤ time i

def propagate (p : ℕ → ι → ι → ℝ) (x : ι → ℝ) : List ℕ → ι → ℝ
  | [] => x
  | j::js => run (p j) (propagate p x js)

lemma energy_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (x : ι → ℝ) :
    0 ≤ energy w x := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

namespace Blocks

variable (B : Blocks G p M)

include B

lemma single (ht : 0 < t) (ht' : t ≤ 1) (x : ι → ℝ) :
    energy (G.weight t) (run (p 0) x) ≤
      (1 - 1/M + t * W * M)^2 * energy (G.weight t) x := by
  have hM := B.size
  have hm : 0 < M := zero_lt_one.trans_le hM
  have he (i : ι) : 1/M * B.time i ≤ 1 := by
    rw [one_div, ← div_eq_inv_mul, div_le_one hm]
    exact B.upper i
  have hr (i : ι) : ∑ l, p 0 i l * B.time l ≤ (1-1/M) * B.time i := by
    linarith [B.hit i,he i]
  have hr' (i : ι) : ∑ l, B.rev 0 i l * B.time l ≤ (1-1/M) * B.time i := by
    linarith [B.revHit i,he i]
  exact (B.admissible 0).estimate ht ht' B.lower B.upper hM
    (sub_nonneg.mpr (div_le_self (by norm_num) hM)) hr hr' x

theorem step (ht : 0 < t) (ht' : t ≤ 1) (x : ι → ℝ) (j : ℕ) :
    energy (G.weight t) (run (p j) x) ≤
      exp (t * W * M - (if j = 0 then 1 else 0)/M)^2 * energy (G.weight t) x := by
  have hM := B.size
  have hW := G.size
  have he := energy_nonneg (fun i => (G.pos ht i).le) x
  by_cases hj : j = 0
  · subst j
    rw [ite_eq_left rfl]
    refine (B.single ht ht' x).trans ?_
    have h₁ : 0 ≤ 1-1/M := sub_nonneg.mpr (div_le_self (by norm_num) hM)
    apply mul_le_mul_of_nonneg_right _ he
    apply pow_le_pow_left₀ (by positivity)
    linarith [Real.add_one_le_exp (t*W*M - 1/M)]
  rw [ite_eq_right hj, zero_div, sub_zero]
  have hr (i : ι) : ∑ l, p j i l * (1:ℝ) ≤ 1 * 1 := by
    simpa using (B.admissible j).row i
  have hs (i : ι) : ∑ l, B.rev j i l * (1:ℝ) ≤ 1 * 1 := by
    simpa using (B.admissible j).revRow i
  refine ((B.admissible j).estimate (f:=fun _ => 1) ht ht' (fun _ => le_rfl)
    (fun _ => hM) hM zero_le_one hr hs x).trans ?_
  apply mul_le_mul_of_nonneg_right _ he
  apply pow_le_pow_left₀ (by positivity)
  rw [add_comm]
  exact Real.add_one_le_exp _

theorem product (ht : 0 < t) (ht' : t ≤ 1) (x : ι → ℝ) (js : List ℕ) :
    energy (G.weight t) (propagate p x js) ≤
      exp (js.length * (t*W*M) - (hits 1 1 js : ℝ)/M)^2 * energy (G.weight t) x := by
  induction js with
  | nil => simp [propagate, hits]
  | cons j js ih =>
    rw [propagate]
    refine (B.step ht ht' _ j).trans ((mul_le_mul_of_nonneg_left ih
      (sq_nonneg _)).trans_eq ?_)
    rw [← mul_assoc, ← mul_pow, ← exp_add, List.length_cons, hits_cons]
    simp only [Nat.cast_add, Nat.cast_one, apply_ite Nat.cast, Nat.cast_zero]
    congr 3
    ring

theorem coordinate (ht : 0 < t) (ht' : t ≤ 1) {x : ι → ℝ}
    (hx : ∀ i, x i = 0 ∨ x i = 1) (js : List ℕ) (i : ι) :
    propagate p x js i ≤ (W/t^D) * exp (js.length * (t*W*M) - (hits 1 1 js : ℝ)/M) := by
  have hw := fun i => (G.pos ht i).le
  have hW := G.size
  have he := (coord_le_energy hw (propagate p x js) i).trans
    ((B.product ht ht' x js).trans (mul_le_mul_of_nonneg_left
      ((energy_le hw hx).trans (G.weight_mass ht ht')) (sq_nonneg _)))
  have hh := (mul_le_mul_of_nonneg_right (G.weight_lower ht ht' i)
    (sq_nonneg (propagate p x js i))).trans he
  let A := exp (js.length * (t*W*M) - (hits 1 1 js : ℝ)/M)
  have hm : (propagate p x js i)^2 ≤ A^2 * (W/t^D) := by
    rw [← mul_div_assoc, le_div_iff₀ (pow_pos ht D), mul_comm]
    exact hh
  have h₁ : 1 ≤ W/t^D := (one_le_div (pow_pos ht D)).mpr
    ((pow_le_one₀ ht.le ht').trans hW)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_comm]
  exact hm.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ h₁ (by decide : 2 ≠ 0)) (sq_nonneg _))

/-- Survival on a word of length at most n, with at most D grade drops. -/
theorem survival {x : ι → ℝ} (hx : ∀ i, x i = 0 ∨ x i = 1)
    {n : ℕ} (js : List ℕ) (hn : js.length ≤ n) (i : ι) :
    propagate p x js i ≤ exp 1 * W * (((n:ℝ)+1)*W*M)^D *
      exp (-(hits 1 1 js : ℝ)/M) := by
  let A := ((n:ℝ)+1)*W*M
  have hw := G.size
  have hm := B.size
  have ha : 1 ≤ A :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (by simp) hw) hm
  have hpos := zero_lt_one.trans_le ha
  have ht := one_div_le_one_div_of_le zero_lt_one ha
  rw [one_div, one_div, inv_one] at ht
  refine (B.coordinate (inv_pos.mpr hpos) ht hx js i).trans ?_
  have hh : (js.length:ℝ) * (A⁻¹*W*M) ≤ 1 := by
    rw [show (js.length:ℝ) * (A⁻¹*W*M) = ((js.length:ℝ)*W*M)/A by ring,div_le_one hpos]
    dsimp [A]
    gcongr
    exact (Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one)
  rw [inv_pow, div_inv_eq_mul, sub_eq_add_neg, Real.exp_add, ← neg_div]
  change W * A^D * _ ≤ exp 1 * W * A^D * _
  calc
    _ ≤ W * A^D * (exp 1 * exp (-(hits 1 1 js : ℝ)/M)) := by gcongr
    _ = _ := by ring

end Blocks

end Kpz.ThermalRegister
