import Kpz.Profile.ScatterAnalyticCut
import Kpz.Setting.Shift

/-!
# Extending the physical interval

The physical action can be enlarged by padding the observable with
identities. Lifting this representation through the auxiliary index
leaves every auxiliary matrix unchanged.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound Kpz.Lax Kpz.Rows Kpz.Rows.Gate Kpz.Setting

namespace Kpz.Profile.Scatter

variable {α β γ : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
  {d r b : ℕ} [NeZero d]

variable (α) in
def extendSite (f : Matrix β β ℂ →ₐ[ℂ] Matrix γ γ ℂ) :
    Matrix (α × β) (α × β) ℂ →ₐ[ℂ] Matrix (α × γ) (α × γ) ℂ :=
  (Matrix.compAlgEquiv α γ ℂ ℂ).toAlgHom.comp
    (f.mapMatrix.comp (Matrix.compAlgEquiv α β ℂ ℂ).symm.toAlgHom)

variable (f : Matrix β β ℂ →ₐ[ℂ] Matrix γ γ ℂ)

lemma extendSite_apply (X : Matrix (α × β) (α × β) ℂ) (a a' : α) (c c' : γ) :
    extendSite α f X (a,c) (a',c') = f (Matrix.of fun i j => X (a,i) (a',j)) c c' := rfl

lemma extendSite_aux (Q : Matrix α α ℂ) :
    extendSite α f (auxHom α β Q) = auxHom α γ Q := by
  ext ⟨a,c⟩ ⟨a',c'⟩
  rw [extendSite_apply]
  have he : (Matrix.of fun i j => auxHom α β Q (a,i) (a',j)) =
      Q a a' • (1 : Matrix β β ℂ) := by
    ext i j
    simp only [of_apply, auxHom_apply, kronecker_apply, Matrix.smul_apply, smul_eq_mul]
  rw [he, map_smul, map_one, auxHom_apply, kronecker_apply, Matrix.smul_apply, smul_eq_mul]

lemma extendSite_phys (B : Matrix β β ℂ) :
    extendSite α f (siteHom α β B) = siteHom α γ (f B) := by
  ext ⟨a,c⟩ ⟨a',c'⟩
  rw [extendSite_apply]
  have he : (Matrix.of fun i j => siteHom α β B (a,i) (a',j)) =
      (1 : Matrix α α ℂ) a a' • B := by
    ext i j
    simp only [of_apply, siteHom_apply, kronecker_apply, Matrix.smul_apply, smul_eq_mul]
  rw [he, map_smul, siteHom_apply, kronecker_apply, Matrix.smul_apply, smul_eq_mul]

lemma extendSite_adj (hf : ∀ X, (f X)ᴴ = f Xᴴ) (X : Matrix (α × β) (α × β) ℂ) :
    (extendSite α f X)ᴴ = extendSite α f Xᴴ := by
  ext ⟨a,c⟩ ⟨a',c'⟩
  change (f (Matrix.of fun i j => X (a',i) (a,j)))ᴴ c c' = _
  rw [hf]
  rfl

variable (d) in
def padHom (p : ℤ) (b r : ℕ) :
    Matrix (Cfg d r) (Cfg d r) ℂ →ₐ[ℂ] Matrix (Cfg d (b+r)) (Cfg d (b+r)) ℂ :=
  AlgHom.ofLinearMap (padL d p (b+r) b r) (padL_one p _ _ _) (padL_mul le_rfl p)

lemma padHom_apply (p : ℤ) (X : Matrix (Cfg d r) (Cfg d r) ℂ) :
    padHom d p b r X = toMat p (b+r) (emb (p+b) r X) := rfl

lemma padHom_tensor (p : ℤ) (gs : Fin r → Matrix (Fin d) (Fin d) ℂ) :
    padHom d p b r (tpv gs) = tpv (padF (b+r) b gs) := toMat_emb_tpv le_rfl _ _

lemma padHom_adj (p : ℤ) (b : ℕ) (X : Matrix (Cfg d r) (Cfg d r) ℂ) :
    (padHom d p b r X)ᴴ = padHom d p b r Xᴴ := by
  have ht (gs : Fin r → Matrix (Fin d) (Fin d) ℂ) :
      (padHom d p b r (tpv gs))ᴴ = padHom d p b r (tpv gs)ᴴ := by
    rw [padHom_tensor, tpv_conjTranspose, tpv_conjTranspose, padHom_tensor]
    congr 1
    funext i
    simp only [padF]
    split_ifs <;> simp
  rw [← Kpz.Setting.complete X]
  simp only [map_sum, map_smul, conjTranspose_sum, conjTranspose_smul, Fv, ht]

lemma padHom_local (p : ℤ) (i : Fin r) (A : Matrix (Fin d) (Fin d) ℂ) :
    padHom d p b r (loc i A) = loc (Fin.natAdd b i) A :=
  padL_loc le_rfl p i _ rfl A

lemma padHom_gate (p : ℤ) (i : Fin r) (A : Matrix (α × Fin d) (α × Fin d) ℂ) :
    extendSite α (padHom d p b r) (thA i A) = thA (Fin.natAdd b i) A := by
  obtain ⟨X, rfl⟩ := flatten.surjective A
  rw [flatten_expansion]
  simp only [map_sum, map_mul, thA_aux, thA_site, extendSite_aux, extendSite_phys, padHom_local]

end Kpz.Profile.Scatter
