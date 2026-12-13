import Kpz.Profile.LimitProjection
import Kpz.Profile.ScatterFlatten

/-!
# Extending a row by spectator registers

A unital representation of the auxiliary matrix algebra extends
entrywise to the physical matrix indices. The extension preserves
adjoints and commutes with insertion at each site of a finite row.
-/
noncomputable section

open Filter Topology Matrix Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Cut

variable {α β : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] {d : ℕ}


open Scatter Kpz.LaxFamily

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (f : Matrix ι ι ℂ →ₐ[ℂ] Matrix κ κ ℂ)

variable (β) in
def extend (f : Matrix ι ι ℂ →ₐ[ℂ] Matrix κ κ ℂ) :
    Matrix (ι × β) (ι × β) ℂ →ₐ[ℂ] Matrix (κ × β) (κ × β) ℂ :=
  flatten.toAlgHom.comp (f.mapMatrix.comp flatten.symm.toAlgHom)

lemma extend_flatten (A : Matrix β β (Matrix ι ι ℂ)) :
    extend β f (flatten A) = flatten (f.mapMatrix A) := by
  change flatten (f.mapMatrix (flatten.symm (flatten A))) = _
  rw [AlgEquiv.symm_apply_apply]

lemma extend_entry (A : Matrix (ι × β) (ι × β) ℂ) (a b : κ) (x y : β) :
    extend β f A (a,x) (b,y) = f (blkM A x y) a b := rfl

lemma extend_adj (hf : ∀ A, (f A)ᴴ = f Aᴴ) (A : Matrix (ι × β) (ι × β) ℂ) :
    (extend β f A)ᴴ = extend β f Aᴴ := by
  ext ⟨a,x⟩ ⟨b,y⟩
  change (f (blkM A y x))ᴴ a b = f ((blkM A y x)ᴴ) a b
  rw [hf]

variable (β) in
lemma extend_auxHom (B : Matrix ι ι ℂ) :
    extend β f (auxHom ι β B) = auxHom κ β (f B) := by
  have he (i j : β) : blkM (auxHom ι β B) i j =
      (1 : Matrix β β ℂ) i j • B := by
    ext a b
    simp only [blkM,Matrix.of_apply,auxHom_apply,kronecker_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  ext ⟨a,x⟩ ⟨b,y⟩
  rw [extend_entry,he,map_smul,Matrix.smul_apply,smul_eq_mul,auxHom_apply,kronecker_apply]
  ring

lemma extend_siteHom (B : Matrix β β ℂ) :
    extend β f (siteHom ι β B) = siteHom κ β B := by
  have he (i j : β) : blkM (siteHom ι β B) i j =
      B i j • (1 : Matrix ι ι ℂ) := by
    ext a b
    simp only [blkM,Matrix.of_apply,siteHom_apply,kronecker_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  ext ⟨a,x⟩ ⟨b,y⟩
  rw [extend_entry,he,map_smul,map_one,Matrix.smul_apply,smul_eq_mul,siteHom_apply,
    kronecker_apply]
  ring

lemma extend_thA {r : ℕ} (j : Fin r) (A : Matrix (ι × Fin d) (ι × Fin d) ℂ) :
    extend (Cfg d r) f (thA j A) = thA j (extend (Fin d) f A) := by
  obtain ⟨Z,rfl⟩ := flatten.surjective A
  rw [flatten_expansion]
  simp only [map_sum,map_mul,thA_aux,thA_site,extend_auxHom,extend_siteHom]

end Kpz.Profile.Cut
