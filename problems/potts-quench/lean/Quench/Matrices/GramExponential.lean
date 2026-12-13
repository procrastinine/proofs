module

public import Quench.Matrices.GramField
public import Quench.Matrices.GramPaths
public import Quench.Potts.Columns.Marks

/-!
# A real exponential weight on the first rows of a periodic path

Splitting the field equally between adjacent transfers preserves
positive semidefiniteness of the insertion. The field may be any
real function of a row.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Heat

open Matrix Real Potts
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X] {A : Matrix X X ℝ}
    {B Z : ℝ} {k j m L : ℕ}

def fieldRow (g : X → ℝ) := diagonal fun x => exp (g x / 2)

omit [Fintype X] in
theorem fieldRow_symm (g : X → ℝ) : (fieldRow g)ᵀ = fieldRow g :=
  by ext i j; by_cases h : i = j <;> simp [fieldRow,h,Ne.symm]

theorem fieldRow_sq (g : X → ℝ) :
    fieldRow g ^ 2 = diagonal fun x => exp (g x) := by
  simp only [fieldRow, sq, diagonal_mul_diagonal, ← Real.exp_add, add_halves]

theorem trace_field_paths (A : Matrix X X ℝ) (g : X → ℝ) [NeZero m] (hj : j ≤ m) :
    (∑ x : Fin m → X, pathWeight A x *
      exp (∑ i : Fin j, g (x (Fin.ofNat m i.val)))) =
      trace ((fieldRow g ^ 2 * A) ^ j * A ^ (m-j)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  let M := Fin.append (fun _ : Fin j => fieldRow g ^ 2 * A) (fun _ : Fin k => A)
  have he : ringProduct M = (fieldRow g ^ 2 * A) ^ j * A ^ k := by
    rw [ringProduct_add]
    simp only [M, Fin.append_left, Fin.append_right, ringProduct_const]
  rw [Nat.add_sub_cancel_left, ← he, ringProduct_trace (NeZero.pos _)]
  refine sum_congr rfl fun x _ => ?_
  have hf (i : Fin j) : Fin.ofNat (j+k) i.val = i.castAdd k :=
    Fin.ofNat_val_eq_self (i.castAdd k)
  simp only [pathWeight, Fin.prod_univ_add, M, Fin.append_left, Fin.append_right,
    fieldRow_sq, diagonal_mul, prod_mul_distrib, hf, Real.exp_sum]
  ring

theorem trace_field_total (A : Matrix X X ℝ) (g : X → ℝ) [NeZero m] :
    (∑ x : Fin m → X, pathWeight A x * exp (∑ i, g (x i))) =
      trace ((fieldRow g * A * fieldRow g) ^ m) := by
  simpa only [Fin.ofNat_val_eq_self, Nat.sub_self, pow_zero, mul_one, field_trace]
    using trace_field_paths A g (le_refl m)

theorem Gram.shorten_exponential (h : Gram A) (hB : ∀ i, h.root i ≤ B)
    (g : X → ℝ) (s : ℝ) [NeZero m] [NeZero k] (hj : 0 < j) (hk : j ≤ k) (hm : k ≤ m) :
    (∑ x : Fin m → X, pathWeight A x * exp (s * sample j g x)) ≤
      B ^ (m-k) * ∑ x : Fin k → X, pathWeight A x * exp (s * sample j g x) := by
  let f (a : X) := s * ((j:ℝ)⁻¹ * g a)
  have he (n : ℕ) [NeZero n] (x : Fin n → X) :
      s * sample j g x = ∑ i : Fin j, f (x (Fin.ofNat n i.val)) := by
    simp only [sample, intervalMean, mul_sum, f]
  simp only [he, trace_field_paths A f (hk.trans hm), trace_field_paths A f hk]
  exact h.shorten_field hB _ (fieldRow_symm _) hj hk hm

theorem Gram.extend_exponential (h : Gram A) (g : X → ℝ) [NeZero m] [NeZero j]
    (hZ : 1 ≤ Z) (ht : (∑ x : Fin j → X, pathWeight A x * exp (∑ i, g (x i))) ≤ Z)
    (hj : j ≤ m) (hm : m ≤ L * j) :
    (∑ x : Fin m → X, pathWeight A x * exp (∑ i, g (x i))) ≤ Z ^ (L+1) := by
  rw [trace_field_total] at ht ⊢
  exact (h.sandwich _ (fieldRow_symm g)).extend_trace hZ ht hj hm

end Quench.Heat
end
