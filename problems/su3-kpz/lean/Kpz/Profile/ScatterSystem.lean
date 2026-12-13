import Kpz.Profile.ScatterSuffix

/-!
# The linear system for a suffix

In each row of a monic degree-`b` suffix the unknowns are the `b d`
lower coefficients. Stacking the dual-product tests at all nodes gives
a rectangular matrix with full column rank, for every input. The normal
equations give a determinant formula valid without choosing a minor.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Polynomial
open scoped ComplexOrder

namespace Kpz.Profile.Scatter

variable {α d : Type} [Fintype d] [DecidableEq d] {n : ℕ}

/-- One polynomial row with degree strictly less than `n`. -/
def rowPoly (x : Fin n × d → ℂ) : Matrix Unit d ℂ[X] :=
  Matrix.of fun _ j => ∑ k : Fin n, C (x (k, j)) * X ^ (k : ℕ)

lemma rowPoly_degree (x : Fin n × d → ℂ) : DegreeLE (n - 1) (rowPoly x) := by
  intro i j
  exact natDegree_sum_le_of_forall_le (n := n - 1) Finset.univ (fun k : Fin n => C (x (k, j)) * X ^ (k : ℕ))
    (fun k _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega))

lemma rowPoly_coeff (x : Fin n × d → ℂ) (k : Fin n) (j : d) :
    (rowPoly x () j).coeff k = x (k, j) := by
  simp only [rowPoly, Matrix.of_apply, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj]
  simp

def rowCoeffs (n : ℕ) (M : Matrix d d ℂ[X]) (i : d) (q : Fin n × d) : ℂ :=
  (M i q.2).coeff q.1

lemma recover_row {M : Matrix d d ℂ[X]} (hn : 0 < n) (hm : DegreeLE (n - 1) M)
    (i j : d) : rowPoly (rowCoeffs n M i) () j = M i j := by
  simp only [rowPoly, Matrix.of_apply, rowCoeffs]
  rw [Fin.sum_univ_eq_sum_range (fun k => C ((M i j).coeff k) * X ^ k)]
  exact ((M i j).as_sum_range_C_mul_X_pow' ((hm i j).trans_lt (by omega))).symm

variable (s : α → RowLabel) (L : List α)

/-- Index the equations by a node and the column of a row-vector test. -/
abbrev Tests := Fin (nodes s L).length × d

/-- One block of `d` columns for every unknown coefficient of the row. -/
def system (V : ℂ → Matrix d d ℂ) :
    Matrix (Tests (d := d) s L) (Fin L.length × d) ℂ :=
  Matrix.of fun p q =>
    let z := (nodes s L).get p.1
    z ^ (q.1 : ℕ) * V z q.2 p.2

/-- The negative contribution of the known leading coefficient. -/
def forcing (V : ℂ → Matrix d d ℂ) (i : d) (p : Tests (d := d) s L) : ℂ :=
  let z := (nodes s L).get p.1
  Neg.neg (z ^ L.length * V z i p.2)

lemma system_mulVec (V : ℂ → Matrix d d ℂ) (x : Fin L.length × d → ℂ)
    (t : Fin (nodes s L).length) (j : d) :
    (system s L V *ᵥ x) (t, j) =
      (atZ ((nodes s L).get t) (rowPoly x) * V ((nodes s L).get t)) () j := by
  simp only [system, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.mul_apply, atZ_apply, rowPoly, eval_finsetSum, eval_mul, eval_C, eval_X_pow,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun u _ => ?_
  ring

variable {I A L : List α} {P Q : α → Plane d}

/-- Full column rank of the actual system built from the input product. -/
theorem system_injective (hs : Separated s (A ++ L)) (hl : 0 < L.length)
    (ht : ∀ z, product s I P z = product s (A ++ L) Q z) :
    Function.Injective (system s L (dual s P I)).mulVec := by
  intro x y he
  have hxy : system s L (dual s P I) *ᵥ (x - y) = 0 := by
    rw [mulVec_sub, he, sub_self]
  have hz : rowPoly (x - y) = 0 := by
    apply suffix_kernel s hs hl ht _ (rowPoly_degree _)
    intro z hz
    obtain ⟨t, rfl⟩ := List.mem_iff_get.mp hz
    refine Matrix.ext fun u j => ?_
    cases u
    rw [← system_mulVec, hxy]
    rfl
  apply sub_eq_zero.mp
  funext ⟨k, j⟩
  rw [← rowPoly_coeff (x - y) k j, hz]
  simp

/-- Lower coefficients of the actual suffix, in one row. -/
def solution (Q : α → Plane d) (L : List α) (i : d) : Fin L.length × d → ℂ :=
  rowCoeffs L.length (polyProduct s Q L - (X : ℂ[X]) ^ L.length • 1) i

lemma solution_apply (Q : α → Plane d) (L : List α) (i j : d) (k : Fin L.length) :
    solution s Q L i (k, j) = (polyProduct s Q L i j).coeff k := by
  simp only [solution, rowCoeffs, Matrix.sub_apply, coeff_sub, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply]
  split
  · simp [coeff_X_pow, Nat.ne_of_lt k.isLt]
  · simp

lemma system_solution (hl : 0 < L.length)
    (ht : ∀ z, product s I P z = product s (A ++ L) Q z) (i : d) :
    system s L (dual s P I) *ᵥ solution s Q L i = forcing s L (dual s P I) i := by
  funext ⟨t, j⟩
  let z := (nodes s L).get t
  have hz : z ∈ nodes s L := List.get_mem _ _
  let R := polyProduct s Q L - (X : ℂ[X]) ^ L.length • 1
  have he : atZ z R * dual s P I z = -(z ^ L.length • dual s P I z) := by
    unfold R
    rw [atZ_sub, Matrix.sub_mul, suffix_equations s ht z hz, atZ_smul, eval_X_pow, atZ_one,
      Matrix.smul_mul, Matrix.one_mul, zero_sub]
  rw [system_mulVec]
  change (atZ z (rowPoly (solution s Q L i)) * dual s P I z) () j = _
  have hr : (atZ z (rowPoly (solution s Q L i)) * dual s P I z) () j =
      (atZ z R * dual s P I z) i j := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [atZ_apply, atZ_apply, solution, recover_row hl (degree_remainder s Q L)]
  rw [hr, he]
  rfl

section Normal

variable {m k : Type} [Fintype m] [Fintype k] [DecidableEq k]

lemma normal_det_ne_zero {M : Matrix m k ℂ} (hinj : Function.Injective M.mulVec) :
    (Mᴴ * M).det ≠ 0 := by
  apply IsUnit.ne_zero
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y he
  have hz : (Mᴴ * M) *ᵥ (x - y) = 0 := by rw [mulVec_sub, he, sub_self]
  have h := (Matrix.conjTranspose_mul_self_mulVec_eq_zero M (x - y)).mp hz
  rw [mulVec_sub, sub_eq_zero] at h
  exact hinj h

lemma cramer_normal {M : Matrix m k ℂ} {x : k → ℂ} {y : m → ℂ}
    (he : M *ᵥ x = y) (i : k) :
    ((Mᴴ * M).updateCol i (Mᴴ *ᵥ y)).det = (Mᴴ * M).det * x i := by
  rw [← he, mulVec_mulVec, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec,
    mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

end Normal

/-- A determinant formula on the entire parameter space. -/
theorem suffix_determinants (hs : Separated s (A ++ L)) (hl : 0 < L.length)
    (ht : ∀ z, product s I P z = product s (A ++ L) Q z) (i : d) :
    let M := system s L (dual s P I)
    let y := forcing s L (dual s P I) i
    (Mᴴ * M).det ≠ 0 ∧
      ∀ (k : Fin L.length) (j : d),
        ((Mᴴ * M).updateCol (k, j) (Mᴴ *ᵥ y)).det =
          (Mᴴ * M).det * (polyProduct s Q L i j).coeff k := by
  refine ⟨normal_det_ne_zero (system_injective s hs hl ht), fun k j => ?_⟩
  exact (cramer_normal (system_solution s hl ht i) (k, j)).trans
    (congrArg (_ * ·) (solution_apply s Q L i j k))

end Kpz.Profile.Scatter
