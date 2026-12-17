import Mathlib

/-!
# Weighted estimates for a block of register transitions

For a nonnegative transition matrix, use a positive test function
in both the row and the weighted column inequality. Cauchy--Schwarz
then bounds the operator norm on the weighted Euclidean space. In
the application the test function on a single site is the absorption
time, while on a longer block it is constant.
-/

noncomputable section

open Finset

namespace Kpz.ThermalRegister

variable {ι : Type*} [Fintype ι] {p : ι → ι → ℝ} {w f : ι → ℝ} {q : ℝ}

def run (p : ι → ι → ℝ) (x : ι → ℝ) : ι → ℝ := fun i => ∑ j, p i j * x j

def energy (w x : ι → ℝ) : ℝ := ∑ i, w i * (x i)^2

lemma weighted_row (hp : ∀ i j, 0 ≤ p i j) (hf : ∀ i, 0 < f i)
    (hr : ∀ i, ∑ j, p i j * f j ≤ q * f i) (x : ι → ℝ) (i : ι) :
    (run p x i)^2 ≤ q * f i * ∑ j, p i j * ((x j)^2 / f j) := by
  have hn (j : ι) : 0 ≤ p i j * ((x j)^2 / f j) :=
    mul_nonneg (hp i j) (div_nonneg (sq_nonneg _) (hf j).le)
  apply le_trans _ (mul_le_mul_of_nonneg_right (hr i) (sum_nonneg fun j _ => hn j))
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun j _ => mul_nonneg (hp i j) (hf j).le) (fun j _ => hn j)
  intro j _
  have := hf j
  exact le_of_eq (by field_simp)

/-- The Schur test with the same positive potential on both sides. -/
theorem schur (hp : ∀ i j, 0 ≤ p i j) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, 0 < f i) (hq : 0 ≤ q)
    (hr : ∀ i, ∑ j, p i j * f j ≤ q * f i)
    (hc : ∀ j, ∑ i, w i * p i j * f i ≤ q * (w j * f j)) (x : ι → ℝ) :
    energy w (run p x) ≤ q^2 * energy w x := by
  calc
    _ ≤ ∑ i, w i * (q * f i * ∑ j, p i j * ((x j)^2 / f j)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (weighted_row hp hf hr x i) (hw i)
    _ = ∑ j, q * (∑ i, w i * p i j * f i) * ((x j)^2 / f j) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ j, q * (q * (w j * f j)) * ((x j)^2 / f j) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hc j) hq) (div_nonneg (sq_nonneg _) (hf j).le)
    _ = _ := by
      rw [energy,Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := hf j
      field_simp

theorem energy_le {x : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, x i = 0 ∨ x i = 1) :
    energy w x ≤ ∑ i, w i := by
  apply Finset.sum_le_sum
  intro i _
  rcases hx i with h | h
  · rw [h, zero_pow (by decide), mul_zero]
    exact hw i
  rw [h, one_pow, mul_one]

theorem coord_le_energy (hw : ∀ i, 0 ≤ w i) (x : ι → ℝ) (i : ι) :
    w i * (x i)^2 ≤ energy w x :=
  Finset.single_le_sum (f := fun i => w i * (x i)^2)
    (fun j _ => mul_nonneg (hw j) (sq_nonneg _)) (mem_univ i)

end Kpz.ThermalRegister
