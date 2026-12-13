module

public import Kpz.Profile.WaveUniformDistance
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# An orthonormal basis adapted to all initial column spaces

The last column of the inverse of a leading Gram matrix gives
a vector orthogonal to all preceding columns. Normalizing these
vectors constructs a triangular factorization in which the basis
depends measurably on the matrix and commutes with left unitary
multiplication.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.QR

variable {n k : ℕ} {G : SquareMatrix k} {A : Matrix (Fin n) (Fin k) ℂ}

def aux (G : SquareMatrix k) : SquareMatrix k := Matrix.of fun i j =>
  if h : i.val ≤ j.val then
    (principal j.isLt G)⁻¹ ⟨i.val,Nat.lt_succ_of_le h⟩ (Fin.last j.val)
  else 0

def pivot (G : SquareMatrix k) (j : Fin k) := Real.sqrt (aux G j j).re

def scale (G : SquareMatrix k) (j : Fin k) := (pivot G j : ℂ)⁻¹

def change (G : SquareMatrix k) := aux G * diagonal (scale G)

def orth (A : Matrix (Fin n) (Fin k) ℂ) := A * change (Aᴴ * A)

lemma aux_upper (G : SquareMatrix k) : (aux G).BlockTriangular id := by
  intro i j hij
  exact dite_eq_right (Nat.not_le_of_lt hij)

lemma change_upper (G : SquareMatrix k) : (change G).BlockTriangular id := by
  intro i j hij
  rw [change,mul_diagonal,aux_upper G hij,zero_mul]

lemma square {A : SquareMatrix n} (h : A.det ≠ 0) : (Aᴴ * A).PosDef :=
  left_gram (Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr h))

lemma principal_pos (h : G.PosDef) (j : Fin k) : (principal j.isLt G).PosDef :=
  h.submatrix (Fin.castLE_injective j.isLt)

lemma aux_pos (h : G.PosDef) (j : Fin k) : 0 < aux G j j := by
  rw [aux,Matrix.of_apply,dite_eq_left le_rfl]
  exact (principal_pos h j).inv.diag_pos

lemma pivot_pos (h : G.PosDef) (j : Fin k) : 0 < pivot G j :=
  Real.sqrt_pos.mpr (Complex.pos_iff.mp (aux_pos h j)).1

lemma pivot_sq (h : G.PosDef) (j : Fin k) : (pivot G j : ℂ)^2 = aux G j j := by
  have hj := Complex.pos_iff.mp (aux_pos h j)
  rw [pivot,← Complex.ofReal_pow,Real.sq_sqrt hj.1.le]
  exact Complex.ext rfl hj.2

lemma solve (h : G.PosDef) {i j : Fin k} (hij : i ≤ j) :
    (G * aux G) i j = if i = j then 1 else 0 := by
  let e := Fin.castLE j.isLt
  let r : Fin (j.val+1) := ⟨i.val,Nat.lt_succ_of_le hij⟩
  let l := Fin.last j.val
  let T := principal j.isLt G
  have hi : (T*T⁻¹) r l = (G*aux G) i j := by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    refine Fintype.sum_of_injective e (Fin.castLE_injective _) _ _ ?_ ?_
    · intro a ha
      have hja : j < a := lt_of_not_ge fun hj => ha ⟨⟨a.val,Nat.lt_succ_of_le hj⟩,rfl⟩
      rw [aux_upper G hja,mul_zero]
    intro a
    rw [aux,Matrix.of_apply,dite_eq_left (show (e a).val ≤ j.val from Nat.le_of_lt_succ a.isLt)]
    rfl
  have ht : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det _).mp (principal_pos h j).isUnit
  rw [← hi,Matrix.mul_nonsing_inv T ht,Matrix.one_apply]
  simp only [Fin.ext_iff,r,l,Fin.val_last]

lemma lower (h : G.PosDef) {i j : Fin k} (hij : i < j) :
    (G * change G) i j = 0 := by
  rw [change,← Matrix.mul_assoc,mul_diagonal,solve h hij.le,ite_eq_right hij.ne,zero_mul]

lemma diagonal_aux (h : G.PosDef) (j : Fin k) :
    ((aux G)ᴴ * (G * aux G)) j j = aux G j j := by
  rw [Matrix.mul_apply,Finset.sum_eq_single j]
  · rw [solve h le_rfl,ite_eq_left rfl,mul_one,conjTranspose_apply,← pivot_sq h]
    simp
  · intro i _ hij
    rcases lt_or_gt_of_ne hij with hl|hl
    · rw [solve h hl.le,ite_eq_right hij,mul_zero]
    rw [conjTranspose_apply,aux_upper G hl,star_zero,zero_mul]
  simp

lemma orthogram (h : G.PosDef) : (change G)ᴴ * (G * change G) = 1 := by
  have he : ((change G)ᴴ * (G * change G)).IsHermitian := by
    rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,h.isHermitian.eq,
      conjTranspose_conjTranspose,Matrix.mul_assoc]
  have hz (i j : Fin k) (hij : i < j) : ((change G)ᴴ * (G * change G)) i j = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero (fun l _ => ?_)
    rcases lt_or_ge l j with hl|hl
    · rw [lower h hl,mul_zero]
    rw [conjTranspose_apply,change_upper G (hij.trans_le hl),star_zero,zero_mul]
  ext i j
  rcases lt_trichotomy i j with hl|rfl|hl
  · rw [hz i j hl,one_apply_ne hl.ne]
  · have hs : (diagonal (scale G))ᴴ = diagonal (scale G) := by
      ext p q
      by_cases hp : p = q
      · subst q
        simp [scale]
      simp [diagonal_apply_ne _ hp,diagonal_apply_ne _ (Ne.symm hp)]
    rw [change,conjTranspose_mul,hs,← Matrix.mul_assoc G,← Matrix.mul_assoc,
      Matrix.mul_assoc _ (aux G)ᴴ,
      mul_diagonal,diagonal_mul,diagonal_aux h,← pivot_sq h,Matrix.one_apply_eq,scale]
    have hp := pivot_pos h i
    field_simp
  rw [← he.apply,hz j i hl,star_zero,one_apply_ne hl.ne']

lemma iso (h : (Aᴴ * A).PosDef) : (orth A)ᴴ * orth A = 1 := by
  rw [orth,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ]
  exact orthogram h

lemma tri (h : (Aᴴ * A).PosDef) : ((orth A)ᴴ * A).BlockTriangular id := by
  intro i j hij
  change j < i at hij
  rw [← conjTranspose_conjTranspose ((orth A)ᴴ * A),conjTranspose_apply,conjTranspose_mul,
    conjTranspose_conjTranspose,orth,← Matrix.mul_assoc,lower h hij,star_zero]

lemma left (U : SquareMatrix n) (hu : Uᴴ * U = 1) (A : Matrix (Fin n) (Fin k) ℂ) :
    orth (U*A) = U * orth A := by
  rw [orth,orth,conjTranspose_mul,Matrix.mul_assoc Aᴴ,← Matrix.mul_assoc Uᴴ,
    hu,Matrix.one_mul,Matrix.mul_assoc]

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω]

lemma measurable_of_entries [MeasurableSpace (Matrix (Fin n) (Fin k) ℂ)]
    [BorelSpace (Matrix (Fin n) (Fin k) ℂ)] {f : Ω → Matrix (Fin n) (Fin k) ℂ}
    (h : ∀ i j, Measurable (fun x => f x i j)) : Measurable f := by
  let g := fun x : Fin n → Fin k → ℂ => Matrix.of x
  have hg : Continuous g :=
    continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
  exact hg.measurable.comp (Measurable.of_eval fun i => Measurable.of_eval fun j => h i j)

lemma inverse_entries {f : Ω → SquareMatrix k} (h : ∀ i j, Measurable (fun x => f x i j))
    (i j : Fin k) : Measurable (fun x => (f x)⁻¹ i j) := by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact (entries_measurable h continuous_id.matrix_det).inv.mul
    (entries_measurable h (continuous_id.matrix_adjugate.matrix_elem i j))

lemma aux_entries {f : Ω → SquareMatrix k} (h : ∀ i j, Measurable (fun x => f x i j))
    (i j : Fin k) : Measurable (fun x => aux (f x) i j) := by
  simp only [aux,Matrix.of_apply]
  split
  · exact inverse_entries (f := fun x => principal j.isLt (f x)) (fun _ _ => h _ _) _ _
  exact measurable_const

lemma orth_entries {f : Ω → Matrix (Fin n) (Fin k) ℂ} (h : ∀ i j, Measurable (fun x => f x i j))
    (i : Fin n) (j : Fin k) : Measurable (fun x => orth (f x) i j) := by
  let G (x : Ω) := (f x)ᴴ * f x
  have hg (a b : Fin k) : Measurable (fun x => G x a b) := by
    simp only [G,Matrix.mul_apply,conjTranspose_apply]
    exact Finset.measurable_sum _ fun l _ => (continuous_star.measurable.comp (h l a)).mul (h l b)
  have hs : Measurable (fun x => scale (G x) j) :=
    (Complex.measurable_ofReal.comp
      (Complex.continuous_re.measurable.comp (aux_entries hg j j)).sqrt).inv
  simp only [orth,change,← Matrix.mul_assoc,mul_diagonal]
  simp only [Matrix.mul_apply]
  exact (Finset.measurable_sum _ fun l _ => (h i l).mul (aux_entries hg l j)).mul hs

theorem measurable (n k : ℕ) [MeasurableSpace (Matrix (Fin n) (Fin k) ℂ)]
    [BorelSpace (Matrix (Fin n) (Fin k) ℂ)] : Measurable (orth (n := n) (k := k)) :=
  measurable_of_entries (orth_entries (f := id)
    fun i j => (continuous_id.matrix_elem i j).measurable)

end Measurability

end Kpz.Profile.UniformColour.Certificate.Angular.QR
