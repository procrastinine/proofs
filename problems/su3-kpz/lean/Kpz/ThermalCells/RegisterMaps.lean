import Kpz.ThermalCells.Grouped

/-!
# Tensoring physical maps with registers

Two operations commute when a cell is embedded in a longer chain.
One can first add the unused register or first change the physical space.
-/

noncomputable section

open Fin.NatCast
open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Cells

open Periodic

variable {α β ι κ γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype γ] [DecidableEq γ]
    {d m L : ℕ}

lemma extend_aux (f : Mat ι →ₐ[ℂ] Mat κ) (X : Mat α) :
    extend α f (auxHom α ι X) = auxHom α κ X := by
  rw [auxHom_apply,extend_kron,map_one,auxHom_apply]

lemma extend_comp (f : Mat ι →ₐ[ℂ] Mat κ) (g : Mat κ →ₐ[ℂ] Mat γ) (X : PairM α ι) :
    extend α g (extend α f X) = extend α (g.comp f) X := by
  rw [kron_decomp X]
  simp only [map_sum,map_smul,map_mul,extend_aux,extend_site,AlgHom.comp_apply]

lemma extend_star (f : Mat ι →ₐ[ℂ] Mat κ) (hf : ∀ X, f Xᴴ = (f X)ᴴ) (X : PairM α ι) :
    extend α f Xᴴ = (extend α f X)ᴴ := by
  rw [kron_decomp X]
  simp only [map_sum,map_smul,map_mul,conjTranspose_sum,conjTranspose_smul,conjTranspose_mul,
    conjTranspose_auxHom,conjTranspose_siteHom,extend_aux,extend_site,hf]

lemma extend_first (f : ChainOp d m →ₐ[ℂ] ChainOp d L) (X : PairM α (Cfg d m)) :
    extend (α × β) f (eA2 β X) = eA2 β (extend α f X) := by
  rw [kron_decomp X]
  simp only [map_sum,map_smul,map_mul,eA2_aux,eA2_site,extend_aux,extend_site]

lemma extend_second (f : ChainOp d m →ₐ[ℂ] ChainOp d L) (X : PairM β (Cfg d m)) :
    extend (α × β) f (eB2 α X) = eB2 α (extend β f X) := by
  rw [kron_decomp X]
  simp only [map_sum,map_smul,map_mul,eB2_aux,eB2_site,extend_aux,extend_site]

lemma extend_at (f : ChainOp d m →ₐ[ℂ] ChainOp d L) (i : Fin m) (j : Fin L)
    (h : ∀ X : One d, f (loc i X) = loc j X) (X : PairM α (Fin d)) :
    extend α f (thA i X) = thA j X := by
  rw [kron_decomp X]
  simp only [map_sum,map_smul,map_mul,thA_aux,thA_site,extend_aux,extend_site,h]

def encode (d m : ℕ) : ChainOp d m ≃ₐ[ℂ] One (d^m) :=
  reindexAlgEquiv ℂ ℂ finFunctionFinEquiv

def placeCell (d m : ℕ) (p : Fin L) : ChainOp d m →ₐ[ℂ] ChainOp d (m*L) :=
  (cellMap d m L).symm.toAlgHom.comp ((locAlg p).comp (encode d m).toAlgHom)

lemma placeCell_apply (p : Fin L) (X : ChainOp d m) :
    cellMap d m L (placeCell d m p X) = loc p (encode d m X) :=
  (cellMap d m L).apply_symm_apply _

lemma placeCell_loc (p : Fin L) (i : Fin m) (X : One d) :
    placeCell d m p (loc i X) = loc (index m L (p,i)) X := by
  apply (cellMap d m L).injective
  rw [placeCell_apply,cellMap_loc]
  rfl

lemma placeCell_star (p : Fin L) (X : ChainOp d m) :
    placeCell d m p Xᴴ = (placeCell d m p X)ᴴ := by
  have he (A : ChainOp d (m*L)) : cellMap d m L Aᴴ = (cellMap d m L A)ᴴ :=
    (conjTranspose_reindex ..).symm
  apply (cellMap d m L).injective
  rw [he,placeCell_apply,placeCell_apply,conjTranspose_loc]
  exact congrArg (loc p) (conjTranspose_reindex ..).symm

end Kpz.Yangian.Cells
