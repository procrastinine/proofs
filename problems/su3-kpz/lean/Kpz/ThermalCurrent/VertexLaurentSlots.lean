import Kpz.ThermalCurrent.VertexLaurentSweepCross

/-!
# Representing independent register algebras

Two commuting unital matrix representations belong to a single
representation of their tensor product. This permits us to perform
crossings in a fixed ambient register regardless of its tensor order.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Profile Kpz.ThermalRegister

namespace Laurent

variable {β γ δ : Type} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {t k : ℕ}

open Kpz.Yangian.Mixed
open PowerSeries (coeff)

open ShortRoot

open Kpz.Lax Kpz.Profile.Cut Kpz.Rows.Finite

variable {m n : ℕ}


abbrev Emb (α β : Type) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] :=
  Mat α →⋆ₐ[ℂ] Mat β

def auxStar (α β : Type) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] :
    Emb α (α × β) :=
  { auxHom α β with map_star' := fun X => (conjTranspose_auxHom X).symm }

def siteStar (α β : Type) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] :
    Emb β (α × β) :=
  { siteHom α β with map_star' := fun X => (conjTranspose_siteHom X).symm }

def extendStar (δ : Type) [Fintype δ] [DecidableEq δ] (f : Emb α β) :
    Emb (α × δ) (β × δ) :=
  { Cut.extend δ f.toAlgHom with
    map_star' := fun X => (extend_adj f.toAlgHom (fun Z => (map_star f Z).symm) X).symm }

lemma extendStar_aux (δ : Type) [Fintype δ] [DecidableEq δ] (f : Emb α β) (X : Mat α) :
    extendStar δ f (auxHom α δ X) = auxHom β δ (f X) :=
  extend_auxHom _ _ _

lemma extendStar_site (f : Emb α β) (Y : Mat δ) :
    extendStar δ f (siteHom α δ Y) = siteHom β δ Y :=
  extend_siteHom _ _

lemma extendStar_entry (f : Emb α β) (Y : PairM α δ) (i j : δ) :
    blkM (extendStar δ f Y) i j = f (blkM Y i j) := rfl

lemma extendStar_comp (f : Emb α β) (g : Emb β γ) (Y : PairM α δ) :
    extendStar δ g (extendStar δ f Y) = extendStar δ (g.comp f) Y := rfl

lemma star_adj (f : Emb α β) (X : Mat α) : f Xᴴ = (f X)ᴴ := map_star _ _

variable (f : Emb α γ) (g : Emb β γ) (hc : ∀ X Y, Commute (f X) (g Y))

def productAlg : PairM α β →ₐ[ℂ] Mat γ :=
  (Algebra.TensorProduct.lift f.toAlgHom g.toAlgHom hc).comp
    (Matrix.kroneckerAlgEquiv α β ℂ).symm.toAlgHom

lemma productAlg_kron (X : Mat α) (Y : Mat β) :
    productAlg f g hc (X ⊗ₖ Y) = f X * g Y := by
  simp only [productAlg,AlgHom.comp_apply,AlgEquiv.toAlgHom_apply,kroneckerAlgEquiv_symm_apply,
    kroneckerLinearEquiv_symm_kronecker,Algebra.TensorProduct.lift_tmul]
  rfl

lemma productAlg_aux (X : Mat α) : productAlg f g hc (auxHom α β X) = f X := by
  rw [auxHom_apply,productAlg_kron,map_one,mul_one]

lemma productAlg_site (Y : Mat β) : productAlg f g hc (siteHom α β Y) = g Y := by
  rw [siteHom_apply,productAlg_kron,map_one,one_mul]

lemma productAlg_star (X : PairM α β) : productAlg f g hc Xᴴ = (productAlg f g hc X)ᴴ := by
  rw [kron_decomp X]
  simp only [conjTranspose_sum,conjTranspose_smul,conjTranspose_mul,conjTranspose_auxHom,
    conjTranspose_siteHom,map_sum,map_smul,map_mul,productAlg_aux,productAlg_site,star_adj]

def productStar : Emb (α × β) γ :=
  { productAlg f g hc with map_star' := productAlg_star f g hc }

lemma productStar_aux (X : Mat α) : productStar f g hc (auxHom α β X) = f X :=
  productAlg_aux f g hc X

lemma productStar_site (Y : Mat β) : productStar f g hc (siteHom α β Y) = g Y :=
  productAlg_site f g hc Y

/-- This expansion makes sense even before independence is imposed. -/
def insertPair (X : PairM α β) : Mat γ :=
  ∑ i, ∑ j, ∑ a, ∑ b, X (i,a) (j,b) •
    (f (Matrix.single i j 1) * g (Matrix.single a b 1))

lemma productStar_apply (X : PairM α β) : productStar f g hc X = insertPair f g X := by
  conv_lhs => rw [kron_decomp X]
  simp only [map_sum,map_smul,map_mul,productStar_aux,productStar_site,insertPair]

lemma insertPair_map (k : Emb γ δ) (X : PairM α β) :
    k (insertPair f g X) = insertPair (k.comp f) (k.comp g) X := by
  simp only [insertPair,map_sum,map_smul,map_mul,StarAlgHom.comp_apply]

end Laurent
end Kpz.ThermalCurrent
