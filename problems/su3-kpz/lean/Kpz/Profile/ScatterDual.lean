import Kpz.Profile.ScatterPolynomial

/-!
# Complementary products and the two roots of each factor

For a product `T` write `T♯(z) = T(conj z)ᴴ`. This is the reverse
product of the complementary factors. Its entries are polynomials of
the same degree bound as those of `T`. The product `T T♯` is scalar
and vanishes precisely at the listed roots.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Polynomial
open scoped ComplexConjugate

namespace Kpz.Profile.Scatter

variable {α d : Type} [Fintype d] [DecidableEq d] (s : α → RowLabel)

/-- The lower and upper roots of every label in order. -/
def nodes : List α → List ℂ
  | [] => []
  | i :: L => (s i).lower :: (s i).upper :: nodes L

lemma nodes_length (L : List α) : (nodes s L).length = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [nodes, List.length_cons, ih]
    omega

lemma mem_nodes {L : List α} {z : ℂ} :
    z ∈ nodes s L ↔ ∃ i ∈ L, z = (s i).lower ∨ z = (s i).upper := by
  induction L with
  | nil => simp [nodes]
  | cons i L ih =>
    simp only [nodes, List.mem_cons, ih]
    grind

lemma real_part_of_node {L : List α} {z : ℂ} (hz : z ∈ nodes s L) :
    ∃ i ∈ L, z.re = -(s i).v := by
  obtain ⟨i, hi, h⟩ := (mem_nodes s).mp hz
  exact ⟨i, hi, h.elim (fun e => by rw [e, RowLabel.lower_re]) (fun e => by rw [e, RowLabel.upper_re])⟩

lemma nodes_nodup {L : List α} (hs : Separated s L) : (nodes s L).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons i L ih =>
    have h {z : ℂ} (he : z.re = -(s i).v) : z ∉ nodes s L := by
      intro hz
      obtain ⟨j, hj, hz'⟩ := real_part_of_node s hz
      exact hs.cons.1 j hj (neg_injective (he.symm.trans hz'))
    simp only [nodes, List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨(s i).root_ne.symm, h (s i).lower_re⟩, h (s i).upper_re, ih hs.cons.2⟩

lemma nodes_disjoint {A L : List α} (hs : Separated s (A ++ L)) {z : ℂ}
    (hz : z ∈ nodes s L) : z ∉ nodes s A := by
  intro hz'
  obtain ⟨i, hi, he⟩ := real_part_of_node s hz'
  obtain ⟨j, hj, he'⟩ := real_part_of_node s hz
  exact (List.pairwise_append.mp hs).2.2 i hi j hj (neg_injective (he.symm.trans he'))

variable (P : α → Plane d)

/-- The complementary product is determined by the product itself. -/
def dual (L : List α) (z : ℂ) : Matrix d d ℂ := (product s L P (conj z))ᴴ

lemma dual_append (A L : List α) (z : ℂ) :
    dual s P (A ++ L) z = dual s P L z * dual s P A z := by
  rw [dual, product_append, conjTranspose_mul]
  rfl

lemma dual_cons (i : α) (L : List α) (z : ℂ) :
    dual s P (i :: L) z = dual s P L z * (s i).factor (1 - (P i).val) z := by
  rw [dual, product_cons, conjTranspose_mul, dual, RowLabel.factor_skew, RowLabel.factor_skew,
    conjTranspose_add, conjTranspose_smul, conjTranspose_one, RowLabel.skew_adjoint _ (P i).property,
    RowLabel.skew_complement, Complex.star_def, map_add, Complex.conj_conj, Complex.conj_ofReal]

/-- Reversing the list and taking orthogonal complements makes `T♯`
an ordinary polynomial product. -/
def dualPoly (L : List α) : Matrix d d ℂ[X] :=
  polyProduct s (fun i => ⟨1 - (P i).val, (P i).property.one_sub⟩) L.reverse

lemma degree_dual (L : List α) : DegreeLE L.length (dualPoly s P L) := by
  unfold dualPoly
  simpa only [List.length_reverse] using
    degree_product s (fun i => ⟨1 - (P i).val, (P i).property.one_sub⟩) L.reverse

lemma atZ_dual (L : List α) (z : ℂ) : atZ z (dualPoly s P L) = dual s P L z := by
  unfold dualPoly
  rw [atZ_product]
  induction L with
  | nil => simp [dual]
  | cons i L ih => rw [List.reverse_cons, product_snoc, ih, dual_cons]

/-- The scalar polynomial after pairing the product with its dual. -/
def denominator (L : List α) (z : ℂ) : ℂ := (L.map fun i => (s i).scalar z).prod

lemma denominator_eq_zero {L : List α} {z : ℂ} : denominator s L z = 0 ↔ z ∈ nodes s L := by
  induction L with
  | nil => simp [denominator, nodes]
  | cons i L ih =>
    change (s i).scalar z * denominator s L z = 0 ↔ _
    simp only [RowLabel.scalar, mul_eq_zero, sub_eq_zero, ih, nodes, List.mem_cons]
    tauto

lemma product_dual (L : List α) (z : ℂ) :
    product s L P z * dual s P L z = denominator s L z • (1 : Matrix d d ℂ) := by
  induction L with
  | nil => simp [dual, denominator]
  | cons i L ih =>
    rw [product_cons, dual_cons, Matrix.mul_assoc, ← Matrix.mul_assoc (product s L P z), ih,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, RowLabel.factor_complement _ (P i).property,
      smul_smul, mul_comm]
    rfl

lemma isUnit_dual {L : List α} {z : ℂ} (hz : z ∉ nodes s L) : IsUnit (dual s P L z) := by
  have h : denominator s L z ≠ 0 := mt (denominator_eq_zero s).mp hz
  apply IsUnit.of_mul_eq_one_right ((denominator s L z)⁻¹ • product s L P z)
  rw [Matrix.smul_mul, product_dual, smul_smul, inv_mul_cancel₀ h, one_smul]

end Kpz.Profile.Scatter
