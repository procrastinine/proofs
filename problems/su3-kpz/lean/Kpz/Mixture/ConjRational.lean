import Kpz.Mixture.ClassFunction
import Kpz.Rep.ClassExpansion
import TauCeti.RepresentationTheory.ClassicalGroups.UnitaryTrick

/-!
# The conjugation representation as a rational representation of `GL(d, ℂ)`

Proof of thm:mixture.  The representation `π(g) X = g_A X g_A^*` of the unitary
group on the operators of `(ℂ^d)^{⊗L}` is the restriction of the representation
`X ↦ g_A X g_A^{-1}` of `GL(d, ℂ)` (`glRep`), whose matrix in the coordinates `X ↦ (X_{σσ'})` is
`g_A ⊗ (g_A^{-1})ᵀ` (`glConj`).  Its matrix entries are polynomials in the entries of `g` and of
`g^{-1}`, so it is a rational representation (`isRationalRep_glRep`), and on a unitary `u` it is
`u_A ⊗ \bar u_A = conjRep A u` (`unitaryConj_apply`).  Rationality is what lets the
highest-weight theory of `GL(d, ℂ)` (the classification of its irreducible rational
representations and their characters, from TauCeti) be applied to the irreducible pieces of `π`.

* `class_unitaryConj`: `Ψ(g) = ⟨W, π(g) W⟩` is a class function on the unitary group
  (`Kpz.Mixture.trace_class`).
-/

noncomputable section
open Matrix Finset
open scoped Kronecker InnerProductSpace
namespace Kpz.Mixture

open Kpz.CurrentBound
open Kpz.Lax Kpz.Experiment Kpz.Rep TauCeti TauCeti.Matrix.GeneralLinearGroup WithLp

variable {d L : ℕ}

/-- `g_A ⊗ (g_A^{-1})ᵀ`: the matrix of `X ↦ g_A X g_A^{-1}` in the coordinates `X ↦ (X_{σσ'})`. -/
def glConj (A : Finset (Fin L)) (g : GL (Fin d) ℂ) :
    Matrix (Cfg d L × Cfg d L) (Cfg d L × Cfg d L) ℂ :=
  tpS A (g : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (tpS A ((g⁻¹ : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ))ᵀ

/-- `g ↦ g_A ⊗ (g_A^{-1})ᵀ` is multiplicative. -/
def glConjHom (A : Finset (Fin L)) :
    GL (Fin d) ℂ →* Matrix (Cfg d L × Cfg d L) (Cfg d L × Cfg d L) ℂ where
  toFun := glConj A
  map_one' := by
    rw [glConj, inv_one, Units.val_one, tpS_one, transpose_one, one_kronecker_one]
  map_mul' g h := by
    rw [glConj, glConj, glConj, _root_.mul_inv_rev, Units.val_mul, Units.val_mul, ← tpS_mul,
      ← tpS_mul, transpose_mul, mul_kronecker_mul]

/-- The representation `X ↦ g_A X g_A^{-1}` of `GL(d, ℂ)` on the operators of `(ℂ^d)^{⊗L}`, in
the coordinates `X ↦ (X_{σσ'})`. -/
abbrev glRep (A : Finset (Fin L)) :
    Representation ℂ (GL (Fin d) ℂ) (EuclideanSpace ℂ (Cfg d L × Cfg d L)) :=
  matRep (glConjHom A)

lemma glConj_apply (A : Finset (Fin L)) (g : GL (Fin d) ℂ) (p q : Cfg d L × Cfg d L) :
    glConj A g p q = (∏ i, (if i ∈ A then (g : Matrix (Fin d) (Fin d) ℂ) else 1) (p.1 i) (q.1 i)) *
      ∏ i, (if i ∈ A then ((g⁻¹ : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) else 1)
        (q.2 i) (p.2 i) := by
  simp only [glConj, kroneckerMap_apply, transpose_apply, tpS, tpv]

/-- A product over the sites of functions of `g` lies in a subalgebra if every factor does. -/
lemma prod_mem_of_mem {S : Subalgebra ℂ (GL (Fin d) ℂ → ℂ)} (f : Fin L → GL (Fin d) ℂ → ℂ)
    (hf : ∀ i, f i ∈ S) : (fun g => ∏ i, f i g) ∈ S := by
  have e : (fun g => ∏ i, f i g) = ∏ i, f i := by
    funext g
    rw [Finset.prod_apply]
  rw [e]
  exact Subalgebra.prod_mem _ fun i _ => hf i

lemma const_mem (S : Subalgebra ℂ (GL (Fin d) ℂ → ℂ)) (c : ℂ) : (fun _ => c) ∈ S :=
  S.algebraMap_mem c

/-- **The conjugation representation of `GL(d, ℂ)` is rational.** -/
theorem isRationalRep_glRep (A : Finset (Fin L)) : IsRationalRep (glRep (d := d) A) := by
  classical
  rw [isRationalRep_iff_forall_mem_rationalFunctions (EuclideanSpace.basisFun _ ℂ).toBasis]
  intro p q
  have e : (fun g : GL (Fin d) ℂ => LinearMap.toMatrix (EuclideanSpace.basisFun _ ℂ).toBasis
      (EuclideanSpace.basisFun _ ℂ).toBasis (glRep A g) p q) = fun g => glConj A g p q := by
    funext g
    change LinearMap.toMatrix _ _ (Matrix.toEuclideanLin (glConj A g)) p q = _
    rw [toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  rw [e]
  simp only [glConj_apply]
  refine Subalgebra.mul_mem _ (prod_mem_of_mem _ fun i => ?_) (prod_mem_of_mem _ fun i => ?_)
  · by_cases hi : i ∈ A
    · simp only [hi, ↓reduceIte]
      exact polynomialFunctions_le_rationalFunctions (entry_mem_polynomialFunctions _ _)
    · simp only [hi, ↓reduceIte]
      exact const_mem _ _
  · by_cases hi : i ∈ A
    · simp only [hi, ↓reduceIte]
      exact entry_inv_mem_rationalFunctions _ _
    · simp only [hi, ↓reduceIte]
      exact const_mem _ _

/-! ### The unitary group -/

/-- `π(u) = u_A ⊗ \bar u_A` on the unitary group (proof of thm:mixture). -/
abbrev unitaryConj (A : Finset (Fin L)) :
    Matrix.unitaryGroup (Fin d) ℂ →* Matrix (Cfg d L × Cfg d L) (Cfg d L × Cfg d L) ℂ :=
  (glConjHom A).comp Unitary.toUnits

lemma tpS_conjTranspose_transpose (A : Finset (Fin L)) (g : Matrix (Fin d) (Fin d) ℂ) :
    (tpS A gᴴ : Matrix (Cfg d L) (Cfg d L) ℂ)ᵀ = (tpS A g).map (starRingEnd ℂ) := by
  rw [← tpS_conjTranspose]
  ext σ τ
  simp [conjTranspose_apply]

lemma unitaryConj_apply (A : Finset (Fin L)) (u : Matrix.unitaryGroup (Fin d) ℂ) :
    unitaryConj A u = conjRep A (u : Matrix (Fin d) (Fin d) ℂ) := by
  change glConj A (Unitary.toUnits u) = _
  rw [glConj, conjRep, ← tpS_conjTranspose_transpose]
  rfl

lemma unitaryConj_unitary (A : Finset (Fin L)) (u : Matrix.unitaryGroup (Fin d) ℂ) :
    unitaryConj A u * (unitaryConj A u)ᴴ = 1 := by
  rw [unitaryConj_apply]
  exact conjRep_unitary A (Matrix.mem_unitaryGroup_iff.1 u.2)

lemma coe_unitary_mul_inv (u v : Matrix.unitaryGroup (Fin d) ℂ) :
    ((v * u * v⁻¹ : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) =
      (v : Matrix (Fin d) (Fin d) ℂ) * u * (v : Matrix (Fin d) (Fin d) ℂ)ᴴ := rfl

/-- The matrix coefficient `⟨W, π(g) W⟩ = Tr(W^* g_A W g_A^*)`, `W` read as a vector of
`EuclideanSpace ℂ (Cfg × Cfg)`. -/
lemma inner_unitaryConj (W : Matrix (Cfg d L) (Cfg d L) ℂ) (A : Finset (Fin L))
    (u : Matrix.unitaryGroup (Fin d) ℂ) :
    ⟪toLp 2 (vecOf W), matRep (unitaryConj A) u (toLp 2 (vecOf W))⟫_ℂ =
      trace (Wᴴ * (tpS A (u : Matrix (Fin d) (Fin d) ℂ) * W *
        (tpS A (u : Matrix (Fin d) (Fin d) ℂ))ᴴ)) := by
  rw [inner_euclidean, matRep_apply, ofLp_toLp, ofLp_toLp, unitaryConj_apply, conjRep, vecOf_dot]

variable [NeZero d] in
/-- **`Ψ` is a class function on the unitary group** (proof of thm:mixture). -/
theorem class_unitaryConj {W : Matrix (Cfg d L) (Cfg d L) ℂ} (hW : SUInvariant W)
    (A : Finset (Fin L)) (u v : Matrix.unitaryGroup (Fin d) ℂ) :
    ⟪toLp 2 (vecOf W), matRep (unitaryConj A) (v * u * v⁻¹) (toLp 2 (vecOf W))⟫_ℂ =
      ⟪toLp 2 (vecOf W), matRep (unitaryConj A) u (toLp 2 (vecOf W))⟫_ℂ := by
  rw [inner_unitaryConj, inner_unitaryConj, coe_unitary_mul_inv]
  exact trace_class hW A _ (Matrix.mem_unitaryGroup_iff.1 v.2)

end Kpz.Mixture
