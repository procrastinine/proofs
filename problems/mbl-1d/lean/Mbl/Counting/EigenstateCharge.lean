module

public import Mbl.Counting.EigenstatePurity

/-!
# Energy eigenstates of fixed total charge

An eigenstate of the sum of the left and right charges has a reduced
state commuting with every spectral projection of the left charge.
Thus purity on just a subset of the energy eigenbasis is enough for
a lower bound on the measured return probability.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting

open Matrix Finset Mbl.TraceBasis Mbl.Memory Mbl.Localization.Entanglement
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

variable {L R I : Type*} [Fintype L] [DecidableEq L] [Fintype I]
    {P : I → Matrix L L ℂ} {A ρ : Matrix L L ℂ} {m : I → ℝ}

theorem commute_sectors (hp : Projective P) (hm : Function.Injective m)
    (hc : Commute (charge P m) ρ) (i : I) : Commute (P i) ρ := by
  classical
  have hz (i j : I) (h : i ≠ j) : P i * ρ * P j = 0 := by
    have he : (m i - m j) • (P i * ρ * P j) = 0 := by
      rw [sub_smul, ← smul_mul_assoc, ← smul_mul_assoc, ← charge_right hp,
        mul_assoc (P i), hc.eq, ← mul_assoc (P i), mul_assoc _ _ (P j),
        charge_left hp, mul_smul_comm, sub_self]
    exact (smul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (hm.ne h))
  have hl : P i * ρ = P i * ρ * P i := by
    conv_lhs => rw [← mul_one (P i * ρ), ← sum_projections hp, Matrix.mul_sum]
    rw [sum_eq_single_of_mem i (mem_univ i)]
    exact fun j _ h => hz i j (Ne.symm h)
  have hr : ρ * P i = P i * ρ * P i := by
    rw [← one_mul (ρ * P i), ← sum_projections hp, Matrix.sum_mul,
      sum_eq_single_of_mem i (mem_univ i), mul_assoc]
    exact fun j _ h => (mul_assoc _ _ _).symm.trans (hz j i h)
  exact hl.trans hr.symm

variable [Fintype R] [DecidableEq R]
    {H U : Matrix (L × R) (L × R) ℂ} {E : L × R → ℝ} {T : ℝ}
    {B : Matrix R R ℂ}

omit [DecidableEq R] in
lemma right_column (B : Matrix R R ℂ) (U : Matrix (L × R) (L × R) ℂ) (i : L × R) :
    column (((1 : Matrix L L ℂ) ⊗ₖ B) * U) i = column U i * Bᵀ := by
  ext
  simp [column, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_comm]

/-- A state in a sector of the sum of the two charges has a reduced
matrix commuting with the charge on the left. -/
theorem charge_reduction (hA : A.IsHermitian) (hB : B.IsHermitian)
    {i : L × R} {q : ℝ}
    (hq : (A ⊗ₖ (1 : Matrix R R ℂ) + (1 : Matrix L L ℂ) ⊗ₖ B) *ᵥ U.col i =
      (q : ℂ) • U.col i) :
    Commute A (column U i * (column U i)ᴴ) := by
  let X := column U i
  have he : A * X + X * Bᵀ = (q : ℂ) • X := by
    unfold X
    rw [← left_column, ← right_column]
    ext l r
    have hh := congrFun hq (l,r)
    change ((_ + _) * U) (l,r) i = _ at hh
    rw [add_mul] at hh
    exact hh
  have he' : Xᴴ * A + Bᵀ * Xᴴ = (q : ℂ) • Xᴴ := by
    have hh := congrArg Matrix.conjTranspose he
    simpa only [conjTranspose_add, conjTranspose_mul, hA.eq, hB.transpose.eq,
      conjTranspose_smul, Complex.star_def, Complex.conj_ofReal] using hh
  change A * (X * Xᴴ) = X * Xᴴ * A
  rw [← Matrix.mul_assoc, Matrix.mul_assoc X Xᴴ, eq_sub_of_add_eq he, eq_sub_of_add_eq he',
    Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc X Bᵀ]

/-- A fixed total charge and purity at least η on a fraction b of
eigenstates imply a return probability at least b η. The charge can
vary with the eigenstate, and other eigenvectors are unrestricted. -/
theorem purity_fraction (hH : H.IsHermitian) (hp : Projective P) (hm : Function.Injective m)
    (hB : B.IsHermitian) (hU : U ∈ unitary (Matrix (L × R) (L × R) ℂ))
    (hE : coords U H = realDiag E) (hT : 0 < T)
    {s : Finset (L × R)} {b η : ℝ} (hb : b ≤ (s.card : ℝ) / (Fintype.card (L × R) : ℝ))
    (hη : 0 ≤ η) (hs : ∀ i ∈ s, η ≤ purity (column U i))
    (hq : ∀ i ∈ s, ∃ q : ℝ,
      (charge P m ⊗ₖ (1 : Matrix R R ℂ) + (1 : Matrix L L ℂ) ⊗ₖ B) *ᵥ U.col i =
        (q : ℂ) • U.col i) :
    b * η ≤ triangular (returnProb (fun m => P m ⊗ₖ (1 : Matrix R R ℂ)) H) T := by
  refine (mul_le_mul_of_nonneg_right hb hη).trans
    (le_trans ?_ (eigenstate_return hH (projective_left hp) hU hE hT))
  rw [div_mul_eq_mul_div, ← nsmul_eq_mul, ← sum_const]
  refine div_le_div_of_nonneg_right (le_trans ?_
    (sum_le_sum_of_subset_of_nonneg (subset_univ s)
      (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _))) (by positivity)
  refine sum_le_sum fun i hi => ?_
  obtain ⟨q, hq⟩ := hq i hi
  exact (hs i hi).trans (eigenstate_purity hp U i (commute_sectors hp hm
    (charge_reduction (charge_hermitian hp m) hB hq)))

end Mbl.Counting
