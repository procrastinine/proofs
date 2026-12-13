module

public import Mbl.Jacobi.Modes
public import Mbl.Jacobi.MomentRecovery

/-!
# The full resolvent and its rows

Expanding in an orthonormal eigenbasis gives resolvent identities
simultaneously at all nodes. Testing a row against a fixed eigenvector
selects one pole and preserves a factor of its site amplitude.
-/

@[expose] public section
noncomputable section

open Finset

namespace Mbl.Jacobi.Modes

variable {n : ℕ} {A : Chain n} {d : Fin n → ℝ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (S : Modes A) (P : Poles S.e d R)

local notation "ι" => algebraMap ℝ R

lemma amplitude (a : Fin n) (i : ℕ) : |S.u a i| ≤ 1 := by
  by_cases hi : i = 0 ∨ n < i
  · rw [S.outside a i hi, abs_zero]; exact zero_le_one
  have hh := S.complete i i (by omega) (by omega)
  rw [ite_eq_left rfl] at hh
  have hs := (single_le_sum (f := fun b => S.u b i * S.u b i)
    (fun b _ => mul_self_nonneg _) (mem_univ a)).trans_eq hh
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- The spectral weights of a resolvent entry. -/
def projection (i j : ℕ) (a : Fin n) := S.u a i * S.u a j

lemma projection_le (i j : ℕ) (a : Fin n) : |S.projection i j a| ≤ |S.u a i| := by
  rw [projection, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (S.amplitude a j)

private lemma contribution (i j : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) (a : Fin n) :
    (P.z - ι (A.v i)) * (ι (S.projection i j a) * P.g a) =
      ι (A.t (i-1)) * (ι (S.projection (i-1) j a) * P.g a) +
      ι (A.t i) * (ι (S.projection (i+1) j a) * P.g a) + ι (S.projection i j a) := by
  have hh : (S.e a - A.v i) * S.projection i j a =
      A.t (i-1) * S.projection (i-1) j a + A.t i * S.projection (i+1) j a := by
    unfold projection
    linear_combination S.u a j * S.eigen a i hi hin
  have he := congrArg (algebraMap ℝ R) hh
  rw [map_mul, map_sub, map_add, map_mul, map_mul] at he
  linear_combination (ι (S.projection i j a)) * P.inv a + P.g a * he

/-- Unlike a first-order regularization this representation admits
residue calculations for products of arbitrary degree. -/
def full : Green A R where
  z := P.z
  ε := 1
  g i j := P.transform (S.projection i j)
  symm i j := by simp only [Poles.transform, projection, mul_comm (S.u _ i)]
  row i j hi hin := by
    have hc : (if i = j then (1:R) else 0) = ∑ a, ι (S.projection i j a) := by
      unfold projection
      rw [← map_sum, S.complete i j hi hin]
      split <;> simp
    rw [hc]
    simp only [Poles.transform, Finset.mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => S.contribution P i j hi hin a

lemma full_outside (i j : ℕ) (hi : i = 0 ∨ n < i) : (S.full P).g i j = 0 := by
  simp [full, Poles.transform, projection, S.outside _ i hi]

lemma full_diag (i : ℕ) : (S.full P).g i i = P.diagonal (fun a => S.u a i) := by
  simp only [full, Poles.diagonal, sq]
  rfl

lemma row_entry (F : R) (i j : ℕ) :
    P.L (F * (S.full P).g i j) = ∑ a, (S.u a i * P.L (F * P.g a)) * S.u a j := by
  simp only [full, Poles.transform, mul_sum, map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_left_comm, P.scalar, projection, mul_right_comm]

lemma row_apply (F : R) (i : ℕ) (a : Fin n) :
    ∑ j : Fin n, S.u a (j.val+1) * P.L (F * (S.full P).g i (j.val+1)) =
      S.u a i * P.L (F * P.g a) := by
  simp_rw [S.row_entry, Finset.mul_sum]
  rw [sum_comm]
  have hh (b : Fin n) :
      ∑ j : Fin n, S.u a (j.val+1) * (S.u b i * P.L (F * P.g b) * S.u b (j.val+1)) =
      S.u b i * P.L (F * P.g b) * (if a = b then 1 else 0) := by
    rw [← S.orthogonal, Finset.mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..
  simp_rw [hh]
  simp

/-- A uniform bound on a row suffices to test every mode. -/
lemma row_bound (F : R) (i : ℕ) {b : ℝ}
    (h : ∀ j, 1 ≤ j → j ≤ n → |P.L (F * (S.full P).g i j)| ≤ b) (a : Fin n) :
    |S.u a i * P.L (F * P.g a)| ≤ n * b := by
  rw [← S.row_apply P F i a]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _j : Fin n, b := by
      apply sum_le_sum
      intro j _
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (S.amplitude _ _)).trans
        (h _ (Nat.succ_pos _) j.isLt)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end Mbl.Jacobi.Modes
