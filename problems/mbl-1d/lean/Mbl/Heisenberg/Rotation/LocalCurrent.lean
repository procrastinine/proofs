module

public import Mbl.Heisenberg.Current
public import Mbl.Heisenberg.Rotation.Field

/-!
# Successive local commutators at a cut

The first commutator of the cumulative number with the exchange involves
only one bond. For later commutators every exchange outside the current
support can be discarded. Thus the relevant row sum is proportional to
the length of the support even in a much larger volume.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Matrix Finset Mbl.Memory
open Mbl.Memory.ProductSystem (rows_residual)
open scoped Matrix.Norms.L2Operator

variable {Λ : Finset ℤ} {A V : Op Λ} {x : ℤ} {r : ℕ} {a : ℝ}

lemma rows_number (Λ : Finset ℤ) (x : ℤ) : Rows (number Λ x) 1 := by
  by_cases hx : x ∈ Λ
  · intro s
    have hn : (∑ r : Config Λ, ‖number Λ x s r‖) = ‖number Λ x s s‖ := by
      refine Finset.sum_eq_single s ?_ (by simp)
      intro r _ hne
      rw [number_apply (⟨x,hx⟩ : ↥Λ), ite_eq_right hne.symm, norm_zero]
    rw [hn, number_apply (⟨x,hx⟩ : ↥Λ), ite_eq_left rfl]
    split <;> simp
  · intro s
    simp [number,hx]

lemma rows_exchange (Λ : Finset ℤ) (x : ℤ) : Rows (exchange Λ x) 1 := by
  rw [exchange]
  split
  · apply Rows.mono (r := 1/2 + 1/4) _ (by norm_num)
    apply Rows.sub
    · intro s
      simp [swapOp, Matrix.smul_apply, mul_ite, apply_ite norm]
    · intro s
      simp [Matrix.one_apply, Matrix.smul_apply, mul_ite, apply_ite norm]
  · intro s
    simp

lemma exchange_symm (Λ : Finset ℤ) (x : ℤ) : (exchange Λ x).IsSymm := by
  rw [exchange]
  split
  · rename_i h
    have hs (i j : ↥Λ) : (swapOp i j).IsSymm := by
      refine Matrix.IsSymm.ext fun s r => ?_
      simp only [swapOp, Matrix.of_apply, swapSites_eq_iff i j r s, eq_comm (a := r)]
    simp only [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul,
      hs _ _ |>.eq, Matrix.transpose_one]
  · simp [Matrix.IsSymm]

lemma bonds_symm (Λ : Finset ℤ) : (bonds Λ).IsSymm := by
  simp only [bonds, Matrix.IsSymm, Matrix.transpose_sum, (exchange_symm Λ _).eq]

lemma bonds_hermitian (Λ : Finset ℤ) : (bonds Λ).IsHermitian :=
  Matrix.isHermitian_iff_isSelfAdjoint.mpr (selfAdjoint_finite_sum (exchange_selfAdjoint Λ) _)

/-- The sites up to r steps around the cut (x,x+1). -/
def collar (x : ℤ) (r : ℕ) := Finset.Ioc (x-r) (x+r)

lemma collar_mono (x : ℤ) : Monotone (collar x) := by
  intro j k hj i hi
  simp only [collar,mem_Ioc] at hi ⊢
  omega

/-- Sum over just the bonds that touch the r-step collar. -/
def near (Λ : Finset ℤ) (x : ℤ) (r : ℕ) :=
  ∑ i ∈ Finset.Icc (x-r) (x+r), exchange Λ i

lemma near_rows (Λ : Finset ℤ) (x : ℤ) (r : ℕ) : Rows (near Λ x r) (2*r+1) := by
  have hc : (Finset.Icc (x-r) (x+r)).card = 2*r+1 := by rw [Int.card_Icc]; omega
  refine (rows_sum (f := fun _ => 1) _ (fun i _ => rows_exchange Λ i)).mono ?_
  rw [sum_const,hc,nsmul_eq_mul,mul_one]
  push_cast
  exact le_rfl

lemma near_supported (Λ : Finset ℤ) (x : ℤ) (r : ℕ) :
    Supported (collar x (r+1)) (near Λ x r) := by
  apply Supported.sum
  intro i hi
  apply (exchange_supported Λ i).mono
  intro j hj
  simp only [mem_Icc] at hi
  simp only [mem_insert, mem_singleton] at hj
  simp only [collar, mem_Ioc]
  omega

lemma near_hermitian (Λ : Finset ℤ) (x : ℤ) (r : ℕ) : (near Λ x r).IsHermitian :=
  Matrix.isHermitian_iff_isSelfAdjoint.mpr (selfAdjoint_finite_sum (exchange_selfAdjoint Λ) _)

lemma near_residual (ha : Supported (collar x r) A) :
    ProductSystem.residual (bonds Λ) A = ProductSystem.residual (near Λ x r) A := by
  rw [ProductSystem.residual, bonds, ProductSystem.residual, near, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_mul, ← sum_sub_distrib, ← sum_sub_distrib]
  let S := Λ ∩ Finset.Icc (x-r) (x+r)
  let f := fun i => A * exchange Λ i - exchange Λ i * A
  have h1 : ∑ i ∈ S, f i = ∑ i ∈ Λ, f i := by
    refine sum_subset inter_subset_left fun i hi h => ?_
    have hd : Disjoint (collar x r) {i,i+1} := by
      have hn : i ∉ Finset.Icc (x-r) (x+r) := fun h' => h (mem_inter.mpr ⟨hi,h'⟩)
      refine Finset.disjoint_left.mpr fun j hj hji => ?_
      simp only [mem_insert, mem_singleton] at hji
      simp only [collar,mem_Ioc] at hj
      simp only [mem_Icc] at hn
      omega
    exact sub_eq_zero.mpr (ha.commute (exchange_supported Λ i) hd).eq
  refine h1.symm.trans (sum_subset inter_subset_right ?_)
  intro i hi hn
  have ht : i ∉ Λ := fun h => hn (mem_inter.mpr ⟨h,hi⟩)
  simp [f,exchange,ht]

lemma first_residual (Λ : Finset ℤ) (x : ℤ) :
    ProductSystem.residual (bonds Λ) (left Λ x) = ProductSystem.residual (exchange Λ x) (number Λ x) := by
  have h := left_current Λ 0 0 x
  rw [H_split, show energy Λ 0 0 = (fun _ => 0) by funext s; simp [energy]] at h
  simp only [realDiag, Complex.ofReal_zero, Matrix.diagonal_zero, zero_add] at h
  rw [ProductSystem.residual, ProductSystem.residual, ← neg_sub, h, neg_sub]

lemma first_supported (Λ : Finset ℤ) (x : ℤ) :
    Supported (collar x 1) (ProductSystem.residual (bonds Λ) (left Λ x)) := by
  rw [first_residual, ProductSystem.residual]
  have hs : {x,x+1} ⊆ collar x 1 := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    simp only [collar,mem_Ioc]
    omega
  have hn := (number_supported Λ x).mono ((singleton_subset_iff.mpr (mem_insert_self _ _)).trans hs)
  have he := (exchange_supported Λ x).mono hs
  exact (hn.mul he).sub (he.mul hn)

lemma first_rows (Λ : Finset ℤ) (x : ℤ) : Rows (ProductSystem.residual (bonds Λ) (left Λ x)) 2 := by
  rw [first_residual]
  exact (rows_residual (rows_exchange Λ x) (rows_number Λ x) zero_le_one zero_le_one).mono
    (by norm_num)

lemma residual_supported (ha : Supported (collar x r) A) :
    Supported (collar x (r+1)) (ProductSystem.residual (bonds Λ) A) := by
  have hv := near_supported Λ x r
  have hu := ha.mono (collar_mono x (Nat.le_succ r))
  rw [near_residual ha, ProductSystem.residual]
  exact (hu.mul hv).sub (hv.mul hu)

lemma residual_rows (ha : Supported (collar x r) A) (hb : Rows A a) (h : 0 ≤ a) :
    Rows (ProductSystem.residual (bonds Λ) A) (2 * (2*r+1) * a) := by
  rw [near_residual ha]
  exact rows_residual (near_rows Λ x r) hb (by positivity) h

lemma residual_norm (ha : Supported (collar x r) A) {a : ℝ} (hb : ‖A‖ ≤ a) :
    ‖ProductSystem.residual (bonds Λ) A‖ ≤ 2 * (2*r+1) * a := by
  rw [near_residual ha, ProductSystem.residual, norm_sub_rev]
  have h := (near_rows Λ x r).opNorm (by positivity) (near_hermitian Λ x r)
  exact (commutator_le _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num))
    hb (norm_nonneg _) (by positivity))

end Mbl.Heisenberg.Rotation

