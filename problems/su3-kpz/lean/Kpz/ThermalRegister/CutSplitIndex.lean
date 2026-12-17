import Kpz.ThermalRegister.CutSplit
import Kpz.ThermalRegister.CutMetric

/-!
# Tensor coordinates on a split chain

The matrix units of individual sites determine a homomorphism out of
a finite spin interval. Thus both identifications of a padded operator
with a tensor factor reduce to the corresponding one-site identities.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

variable [NeZero d]

lemma algHom_eq_of_sites {F G : Obs d n →ₐ[ℂ] Matrix α α ℂ}
    (h : ∀ i : Fin n, ∀ A, F (loc i A) = G (loc i A)) (X : Obs d n) : F X = G X := by
  rw [← complete X,map_sum,map_sum]
  refine sum_congr rfl (fun v _ => ?_)
  rw [map_smul,map_smul]
  congr 1
  have he := list_prod_loc (fun i => fL (v i)) univ.toList univ.nodup_toList
  simp only [Finset.mem_toList,mem_univ,ite_true] at he
  rw [Fv,← he,map_list_prod,map_list_prod,List.map_map,List.map_map]
  simp only [Function.comp_def,h]

def cfgSplit (d : ℕ) (h : n = k+l) : Cfg d n ≃ Cfg d k × Cfg d l :=
  (Equiv.cast (congrArg (Cfg d) h)).trans eC

lemma pad_cfg_left (h : n = k+l) (X : Obs d k) :
    padL d 0 n 0 k X = (auxHom (Cfg d k) (Cfg d l) X).submatrix (cfgSplit d h) (cfgSplit d h) := by
  subst n
  have he : 0+k ≤ k+l := by omega
  refine algHom_eq_of_sites (F:=(Experiment.padStar he 0).toAlgHom)
    (G:=((reindexAlgEquiv ℂ ℂ (eC (d:=d) (R:=k) (k:=l)).symm).toAlgHom.comp
      (auxHom (Cfg d k) (Cfg d l)))) (fun i A => ?_) X
  change padL d 0 (k+l) 0 k (loc i A) = Kpz.Rows.Finite.padR l (loc i A)
  rw [padL_loc he 0 i (Fin.castAdd l i) (by simp),padR_loc]

lemma pad_cfg_right (h : n = k+l) (X : Obs d l) :
    padL d 0 n k l X = (siteHom (Cfg d k) (Cfg d l) X).submatrix (cfgSplit d h) (cfgSplit d h) := by
  subst n
  refine algHom_eq_of_sites (F:=(Experiment.padStar (le_refl (k+l)) 0).toAlgHom)
    (G:=((reindexAlgEquiv ℂ ℂ (eC (d:=d) (R:=k) (k:=l)).symm).toAlgHom.comp
      (siteHom (Cfg d k) (Cfg d l)))) (fun i A => ?_) X
  change padL d 0 (k+l) k l (loc i A) =
    (siteHom (Cfg d k) (Cfg d l) (loc i A)).submatrix eC eC
  rw [padL_loc (le_refl _) 0 i (Fin.natAdd k i) rfl,loc_natAdd]

def splitPhysical (d n : ℕ) :
    Cfg d (edges n+1) ≃ Cfg d (n+2) × Cfg d (n+1) :=
  cfgSplit d (by unfold edges; omega)

def splitJoint (n : ℕ) : Joint α d (edges n+1) ≃⋆ₐ[ℂ]
    PairM α (Cfg d (n+2) × Cfg d (n+1)) :=
  reindexStarAlgEquiv ℂ ℂ (Equiv.prodCongr (Equiv.refl α) (splitPhysical d n))

lemma splitJoint_left (n : ℕ) (A : Joint α d (n+2)) :
    splitJoint n (padHalf false n A) = emb12 A := by
  refine (congrArg (splitJoint n) ?_).trans (StarAlgEquiv.apply_symm_apply _ _)
  refine ext_blocks fun i j => ?_
  change block i j (pad (edges n+1) 0 A) = _
  rw [block_pad,pad_cfg_left (show edges n+1 = (n+2)+(n+1) by unfold edges; omega)]
  ext x y
  change auxHom _ _ (block i j A) (splitPhysical d n x) (splitPhysical d n y) =
    emb12 A (i,splitPhysical d n x) (j,splitPhysical d n y)
  rw [auxHom_apply,kronecker_apply,Matrix.one_apply,emb12,Matrix.of_apply,block_apply]

lemma splitJoint_right (n : ℕ) (A : Joint α d (n+1)) :
    splitJoint n (padHalf true n A) = emb13 A := by
  refine (congrArg (splitJoint n) ?_).trans (StarAlgEquiv.apply_symm_apply _ _)
  refine ext_blocks fun i j => ?_
  change block i j (pad (edges n+1) (n+2) A) = _
  rw [block_pad,pad_cfg_right (show edges n+1 = (n+2)+(n+1) by unfold edges; omega)]
  ext x y
  change siteHom _ _ (block i j A) (splitPhysical d n x) (splitPhysical d n y) =
    emb13 A (i,splitPhysical d n x) (j,splitPhysical d n y)
  rw [siteHom_apply,kronecker_apply,Matrix.one_apply,emb13,Matrix.of_apply,block_apply,mul_comm]


omit [DecidableEq α] [NeZero d] in
@[simp] lemma splitJoint_mul (n : ℕ) (X Y : Joint α d (edges n+1)) :
    splitJoint n (X*Y) = splitJoint n X * splitJoint n Y := map_mul _ _ _

omit [DecidableEq α] [NeZero d] in
@[simp] lemma splitJoint_star (n : ℕ) (X : Joint α d (edges n+1)) :
    splitJoint n Xᴴ = (splitJoint n X)ᴴ := map_star _ _

lemma splitJoint_free (η : Bond d) (n : ℕ) :
    splitJoint n (splitFree η α n) =
      emb12 (free η α (n+1)) + emb13 (free η α n) := by
  rw [splitFree,map_add]
  exact congrArg₂ (· + ·) (splitJoint_left n (free η α (n+1))) (splitJoint_right n (free η α n))

lemma splitJoint_thermalNorm [Nonempty α] (n : ℕ) (H : Joint α d (edges n+1))
    (β : ℝ) (X : Joint α d (edges n+1)) :
    thermalNorm (splitJoint n H) β (splitJoint n X) = thermalNorm H β X := by
  rw [thermalNorm,thermalNorm,← splitJoint_star,← map_mul]
  exact congrArg (fun z : ℂ => Real.sqrt z.re)
    (gibbs_hom (splitJoint n).toStarAlgHom.toAlgHom H (Xᴴ * X) β)

omit [NeZero d] in
lemma splitJoint_aux (n : ℕ) (X : Matrix α α ℂ) :
    splitJoint (d:=d) n (auxHom α _ X) = auxHom α _ X := by
  ext ⟨a,i⟩ ⟨b,j⟩
  change auxHom α _ X (a,(splitPhysical d n).symm i) (b,(splitPhysical d n).symm j) = _
  simp only [auxHom_apply,kronecker_apply,Matrix.one_apply,Equiv.apply_eq_iff_eq]

end Auxiliary
end Kpz.ThermalTransport
