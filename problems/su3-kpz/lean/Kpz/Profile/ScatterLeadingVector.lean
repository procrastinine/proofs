import Kpz.Profile.ScatterLeadingProjection

/-!
# The projected vector on the second register

The highest line of a rectangle is invariant under both diagonal
blocks. Projecting onto this line leaves a highest vector for both
blocks, with the first weight subtracted. The second register can
carry any Hermitian action.
-/

noncomputable section

open Matrix Kpz.Lax Finset
open scoped ComplexOrder

namespace Kpz.Profile.Scatter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {d a s : ℕ}

omit [DecidableEq κ] in
lemma vectorTest_ext {v u : κ → ℂ} (h : ∀ x, vectorTest v x = vectorTest u x) : v = u := by
  apply sub_eq_zero.mp
  apply dotProduct_star_self_eq_zero.mp
  rw [star_sub,sub_dotProduct,sub_eq_zero]
  exact h _

lemma vectorTest_exists (F : (κ → ℂ) →ₗ[ℂ] ℂ) : ∃ y : κ → ℂ, vectorTest y = F := by
  refine ⟨fun i => star (F (Pi.single i 1)), ?_⟩
  ext i
  simp [vectorTest_apply,dotProduct,Pi.single_apply]

namespace RectangleModule

variable (R : RectangleModule ι d a s) {Y : Matrix (Fin d) (Fin d) (Matrix κ κ ℂ)}
  {z : ι × κ → ℂ} {b : Fin d → ℂ}

theorem leadingVector (hy : Yᴴ = Y)
    (hw : Extremal (diagonalAction R.X Y) z b) (hw₀ : z ≠ 0) :
    ∃ y : κ → ℂ, y ≠ 0 ∧ vectorTest y = R.leadingTest z ∧
      (∀ i, Y i i *ᵥ y = (b i - level a s i : ℂ) • y) ∧
      (∀ i j : Fin d, i < j → (j.val < a ∨ a ≤ i.val) → Y j i *ᵥ y = 0) := by
  obtain ⟨y,he⟩ := vectorTest_exists (R.leadingTest z)
  refine ⟨y,fun hz => R.leadingTest_nonzero hy hw hw₀ ?_,he,?_,?_⟩
  · rw [← he,hz]
    ext v
    simp [vectorTest_apply]
  · intro i
    apply vectorTest_ext
    intro v
    have h := R.leadingTest_diag hy hw i v
    rw [← he] at h
    have herm : (Y i i)ᴴ = Y i i := congrArg (fun X => X i i) hy
    rw [vectorTest_apply,dot_mulVec_conj,herm,vectorTest_apply,star_smul,smul_dotProduct,
      star_sub,show star (level a s i : ℂ) = _ from Complex.conj_ofReal _,smul_eq_mul,sub_mul]
    exact eq_sub_of_add_eq' h.symm
  · intro i j hij hj
    apply vectorTest_ext
    intro v
    have herm : (Y j i)ᴴ = Y i j := congrArg (fun X => X i j) hy
    rw [vectorTest_apply,dot_mulVec_conj,herm,vectorTest_apply,star_zero,zero_dotProduct]
    exact (congrArg (fun F : (κ → ℂ) →ₗ[ℂ] ℂ => F (Y i j *ᵥ v)) he).trans
      (R.leadingTest_kill hy hw hij hj v)

end RectangleModule
variable {X : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)}
  {Y : Matrix (Fin d) (Fin d) (Matrix κ κ ℂ)}

lemma flip_action (i j : Fin d) (v : ι × κ → ℂ) :
    diagonalAction Y X i j *ᵥ (v ∘ Prod.swap) = (diagonalAction X Y i j *ᵥ v) ∘ Prod.swap := by
  funext ⟨u,t⟩
  simp [diagonalAction_apply,add_mulVec,Kpz.CurrentBound.auxHom_apply,
    Kpz.CurrentBound.siteHom_apply,mulVec,dotProduct,Fintype.sum_prod_type,
    Matrix.one_apply,add_comm,add_mul,sum_add_distrib]

lemma Extremal.flip {v : ι × κ → ℂ} {w : Fin d → ℂ}
    (h : Extremal (diagonalAction X Y) v w) :
    Extremal (diagonalAction Y X) (v ∘ Prod.swap) w where
  diag i := by rw [flip_action,h.diag]; rfl
  kill i j hij := by rw [flip_action,h.kill i j hij]; rfl

end Kpz.Profile.Scatter
