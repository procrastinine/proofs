module

public import Mbl.Probability.Restriction
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Topology.Instances.Matrix

/-!
# Lower tails for principal determinants at fixed energy

Rows outside the chosen principal set are fixed at the corresponding
rows of the identity. Expanding in one diagonal field then gives a
determinant with one fewer active row as the coefficient. This proves the
lower-tail estimate by conditioning, for any real background matrix.
-/

@[expose] public section
noncomputable section

open Finset Function Matrix MeasureTheory
open scoped ENNReal

namespace Mbl.Jacobi

open Probability

variable {I : Type*} [DecidableEq I] (A : Matrix I I ℝ)

/-- Only the rows in S are used from the physical matrix. The determinant
of this matrix is the corresponding principal determinant. -/
def activeRows (S : Finset I) (x : I → ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => if i ∈ S then (A - diagonal x) i j else (Pi.single i 1 : I → ℝ) j

lemma activeRows_empty (x : I → ℝ) : activeRows A ∅ x = 1 := by
  ext i j
  simp [activeRows, Matrix.one_apply, Pi.single_apply, eq_comm]

lemma continuous_activeRows (S : Finset I) : Continuous (activeRows A S) := by
  apply continuous_matrix
  intro i j
  by_cases h : i ∈ S
  · simp only [activeRows, Matrix.of_apply, h, ite_true]
    change Continuous fun x => A i j - diagonal x i j
    by_cases hij : i = j <;> simp [hij] <;> fun_prop
  · simp only [activeRows, Matrix.of_apply, h, ite_false]
    exact continuous_const

lemma activeRows_update {S : Finset I} {i : I} (hi : i ∉ S) (x : I → ℝ) (t : ℝ) :
    activeRows A S (update x i t) = activeRows A S x := by
  ext k j
  by_cases h : k = i
  · simp [activeRows, h, hi]
  · simp [activeRows, diagonal_apply, update_of_ne h]

lemma activeRows_insert {S : Finset I} {i : I} (x : I → ℝ) (t : ℝ) :
    activeRows A (insert i S) (update x i t) =
      (activeRows A S x).updateRow i (A i + (-t) • Pi.single i 1) := by
  ext k j
  rw [updateRow_apply]
  by_cases h : k = i
  · subst k
    by_cases h' : i = j <;>
      simp [activeRows, diagonal_apply, Pi.single_apply, h', Ne.symm,
        sub_eq_add_neg]
  · simp [activeRows, diagonal_apply, h]

variable [Fintype I]

lemma activeRows_affine {S : Finset I} {i : I} (hi : i ∉ S) (x : I → ℝ) (t : ℝ) :
    (activeRows A (insert i S) (update x i t)).det =
      ((activeRows A S x).updateRow i (A i)).det + (-(activeRows A S x).det) * t := by
  have h : (activeRows A S x).updateRow i (Pi.single i 1) = activeRows A S x := by
    have he : activeRows A S x i = Pi.single i 1 := by
      funext j
      simp [activeRows, hi]
    simpa only [he] using updateRow_eq_self (activeRows A S x) i
  rw [activeRows_insert, det_updateRow_add, det_updateRow_smul, h]
  ring

variable {ρ β s : ℝ}

private lemma measurable_active_det {J : Type*} (e : I ↪ J)
    {B : (J → ℝ) → Matrix I I ℝ} (hB : ∀ i j, Measurable fun x => B x i j) (S : Finset I) :
    Measurable (fun x => (activeRows (B x) S (x ∘ e)).det) := by
  have hc : Continuous (fun p : (I → I → ℝ) × (I → ℝ) => activeRows (Matrix.of p.1) S p.2) := by
    apply continuous_matrix
    intro i j
    by_cases hi : i ∈ S
    · simp only [activeRows, Matrix.of_apply, hi, ite_true]
      change Continuous fun p : (I → I → ℝ) × (I → ℝ) => p.1 i j - diagonal p.2 i j
      by_cases hij : i = j <;> simp [hij] <;> fun_prop
    · simp only [activeRows, Matrix.of_apply, hi, ite_false]
      exact continuous_const
  have hm : Measurable (fun x : J → ℝ => (fun i j => B x i j, x ∘ e)) :=
    (Measurable.of_eval fun i => Measurable.of_eval (hB i)).prodMk
      (Measurable.of_eval fun i => measurable_pi_apply (e i))
  exact hc.matrix_det.measurable.comp hm

/-- The fields in the matrix can be part of a larger family, and the
background may depend measurably on all other fields. The formula for a
finite measure retains its total mass without normalization. -/
theorem principal_det_tail_of_embedding {J : Type*} [DecidableEq J]
    {μ : Measure (J → ℝ)} [IsFiniteMeasure μ]
    (e : I ↪ J) (B : (J → ℝ) → Matrix I I ℝ) (S : Finset I)
    (hμ : ∀ i ∈ S, ConditionalBound μ (e i) (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hsβ : s < β)
    (hB : ∀ i j, Measurable fun x => B x i j)
    (hfix : ∀ i ∈ S, ∀ x t, B (update x (e i) t) = B x) :
    LowerTail μ (fun x => |(activeRows (B x) S (x ∘ e)).det|) s
      (tailCost ρ β s ^ S.card * μ.real Set.univ) := by
  induction S using Finset.induction with
  | empty => simpa [activeRows_empty] using lowerTail_one_finite μ hs
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi, pow_succ', mul_assoc]
    have hc := zero_le_one.trans (one_le_tailCost hρ hsβ)
    have he (x : J → ℝ) (t : ℝ) : update x (e i) t ∘ e = update (x ∘ e) i t := by
      funext k
      by_cases hk : k = i
      · simp [hk]
      · simp [update_of_ne hk, update_of_ne (e.injective.ne hk)]
    have hB' := hfix i (mem_insert_self _ _)
    have hstep := ih (fun j hj => hμ j (mem_insert_of_mem hj))
      (fun j hj => hfix j (mem_insert_of_mem hj))
    refine (hμ i (mem_insert_self _ _)).transfer_affine
      (G := fun x => -(activeRows (B x) S (x ∘ e)).det) hρ hsβ
      (mul_nonneg (pow_nonneg hc _) ENNReal.toReal_nonneg) ?_
      (measurable_active_det e hB S).neg (measurable_active_det e hB _) ?_ ?_
    · simpa only [abs_neg] using hstep
    · intro x t
      rw [hB', he, activeRows_update _ hi]
    · intro x
      refine ⟨((activeRows (B x) S (x ∘ e)).updateRow i (B x i)).det, fun t => ?_⟩
      rw [hB', he, activeRows_affine _ hi]

variable {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ]

theorem principal_det_tail_of_fixed (B : (I → ℝ) → Matrix I I ℝ) (S : Finset I)
    (hμ : ∀ i ∈ S, ConditionalBound μ i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hsβ : s < β)
    (hB : ∀ i j, Measurable fun x => B x i j)
    (hfix : ∀ i ∈ S, ∀ x t, B (update x i t) = B x) :
    LowerTail μ (fun x => |(activeRows (B x) S x).det|) s (tailCost ρ β s ^ S.card) := by
  have h := principal_det_tail_of_embedding (Embedding.refl I) B S hμ hρ hs hsβ hB hfix
  rw [Measure.real_def, measure_univ, ENNReal.toReal_one, mul_one] at h
  exact h

/-- Uniformity in every entry of A allows arbitrary fixed hopping
and arbitrary fixed energy. -/
theorem principal_det_tail (hμ : ∀ i, ConditionalBound μ i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hsβ : s < β) (S : Finset I) :
    LowerTail μ (fun x => |(activeRows A S x).det|) s (tailCost ρ β s ^ S.card) :=
  principal_det_tail_of_fixed (fun _ => A) S (fun i _ => hμ i) hρ hs hsβ
    (fun _ _ => measurable_const) (fun _ _ _ _ => rfl)

/-- Any condition on the outside fields is retained as a probability
factor, even for a non-product law. -/
theorem principal_det_inter (S : Finset I)
    (hμ : ∀ i ∈ S, ConditionalBound μ i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hsβ : s < β)
    {B : Set (I → ℝ)} (hB : MeasurableSet B)
    (hfix : ∀ i ∈ S, ∀ x t, update x i t ∈ B ↔ x ∈ B)
    {δ : ℝ} (hδ : 0 < δ) :
    μ ({x | |(activeRows A S x).det| ≤ δ} ∩ B) ≤
      ENNReal.ofReal (tailCost ρ β s ^ S.card * δ ^ s) * μ B := by
  have h := principal_det_tail_of_embedding (μ := μ.restrict B) (Embedding.refl I)
    (fun _ => A) S (fun i hi => (hμ i hi).restrict hB (hfix i hi)) hρ hs hsβ
    (fun _ _ => measurable_const) (fun _ _ _ _ => rfl) δ hδ
  have hc := zero_le_one.trans (one_le_tailCost hρ hsβ)
  have hm : MeasurableSet {x | |(activeRows A S x).det| ≤ δ} :=
    measurableSet_le ((continuous_activeRows A S).matrix_det.abs.measurable) measurable_const
  rw [← Measure.restrict_apply hm]
  refine h.trans_eq ?_
  rw [powerLaw, Measure.real_def, Measure.restrict_apply_univ,
    mul_right_comm, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (measure_ne_top μ _)]

/-- The deletion polynomial obtained by replacing the row at i with the
corresponding row of the identity. -/
def deletion (i : I) (x : I → ℝ) (z : ℝ) : ℝ :=
  (Matrix.scalar I z - (A + diagonal x)).adjugate i i

lemma deletion_eq (i : I) (x : I → ℝ) (z : ℝ) :
    deletion A i x z = (activeRows (Matrix.scalar I z - A) (univ.erase i) x).det := by
  rw [deletion, adjugate_apply, ← sub_sub]
  congr 1
  ext j k
  by_cases h : j = i <;> simp [activeRows, updateRow_apply, h]

lemma deletion_update (i : I) (x : I → ℝ) (t z : ℝ) :
    deletion A i (update x i t) z = deletion A i x z := by
  rw [deletion_eq, deletion_eq, activeRows_update _ (notMem_erase _ _)]

theorem deletion_tail (hμ : ∀ i, ConditionalBound μ i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hsβ : s < β) (i : I) (z : ℝ) :
    LowerTail μ (fun x => |deletion A i x z|) s (tailCost ρ β s ^ Fintype.card I) := by
  simp_rw [deletion_eq]
  exact (principal_det_tail _ hμ hρ hs hsβ _).mono
    (pow_le_pow_right₀ (one_le_tailCost hρ hsβ) (card_le_univ _))

/-- Changing one diagonal entry gives a polynomial formula without a
choice of coordinates for a principal submatrix. -/
def deletedPolynomial (i : I) :=
  (A - diagonal (Pi.single i 1)).charpoly - A.charpoly

lemma deletedPolynomial_degree (i : I) :
    (deletedPolynomial A i).natDegree ≤ Fintype.card I := by
  unfold deletedPolynomial
  exact Polynomial.natDegree_sub_le _ _ |>.trans (by simp)

lemma deletedPolynomial_eval (i : I) (z : ℝ) :
    (deletedPolynomial A i).eval z = (Matrix.scalar I z - A).adjugate i i := by
  let B := Matrix.scalar I z - A
  have h : Matrix.scalar I z - (A - diagonal (Pi.single i 1)) =
      B.updateRow i (B i + Pi.single i 1) := by
    ext j k
    by_cases hj : j = i
    · subst j
      by_cases hk : i = k <;>
        simp [B, updateRow_self, hk, Ne.symm]
      ring
    · simp [B, diagonal_apply, hj]
  rw [deletedPolynomial, Polynomial.eval_sub, eval_charpoly, eval_charpoly, h, det_updateRow_add,
    updateRow_eq_self, adjugate_apply]
  unfold B
  ring

end Mbl.Jacobi
