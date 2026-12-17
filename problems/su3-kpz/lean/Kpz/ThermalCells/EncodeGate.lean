import Kpz.ThermalCells.PlaceWalk

/-!
# A physical cell as a single site

The gate on a cell acts on the moving register and a site of dimension
`d^m`. In the tensor product of two cells its two placements are exactly
the sweeps of the first and second blocks of microscopic sites.
-/

noncomputable section

open Fin.NatCast
open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Cells

open Periodic

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {d m : ℕ}

def encodeRegister (α : Type) [Fintype α] [DecidableEq α] (d m : ℕ) :=
  extend α (encode d m).toAlgHom

lemma encodeRegister_star (X : PairM α (Cfg d m)) :
    encodeRegister α d m Xᴴ = (encodeRegister α d m X)ᴴ :=
  extend_star _ (fun _ => (conjTranspose_reindex ..).symm) _

def cellGate (R : Gate α d) (m : ℕ) : Gate α (d^m) where
  R := encodeRegister α d m R.Ug
  unit_left := by rw [← encodeRegister_star,← map_mul,R.Ug_unitary.1,map_one]
  unit_right := by rw [← encodeRegister_star,← map_mul,R.Ug_unitary.2,map_one]

lemma encode_left (X : ChainOp d m) :
    twoMap d m (placeCell d m (0 : Fin 2) X) = auxHom _ _ (encode d m X) := by
  rw [twoMap,AlgEquiv.trans_apply,placeCell_apply,auxHom_apply]
  exact (AlgEquiv.symm_apply_eq _).mpr (toCfg_kron_one _).symm

lemma encode_right (X : ChainOp d m) :
    twoMap d m (placeCell d m (1 : Fin 2) X) = siteHom _ _ (encode d m X) := by
  rw [twoMap,AlgEquiv.trans_apply,placeCell_apply,siteHom_apply]
  exact (AlgEquiv.symm_apply_eq _).mpr (toCfg_one_kron _).symm

lemma emb12_aux (X : Mat α) :
    emb12 (κ' := β) (auxHom α β X) = auxHom α (β × β) X := by
  ext ⟨a,b,c⟩ ⟨a',b',c'⟩
  rw [emb12_apply,auxHom_apply,auxHom_apply,kronecker_apply,kronecker_apply]
  simp only [Matrix.one_apply,Prod.mk.injEq]
  split_ifs <;> simp
  all_goals tauto

lemma emb23_site (X : PairM β β) :
    emb23 (ι := α) X = siteHom α _ X := by
  ext ⟨a,b,c⟩ ⟨a',b',c'⟩
  rw [emb23_apply,siteHom_apply,kronecker_apply,Matrix.one_apply]

def pairMap (α : Type) [Fintype α] [DecidableEq α] (d m : ℕ) :=
  extend α (twoMap d m).toAlgHom

lemma pairMap_star (X : PairM α (Cfg d (m*2))) :
    pairMap α d m Xᴴ = (pairMap α d m X)ᴴ :=
  extend_star _ (fun _ => (twoMap_star _).symm) _

lemma pairMap_left (X : PairM α (Cfg d m)) :
    pairMap α d m (inCell (0 : Fin 2) X) =
    emb12 (κ' := Fin (d^m)) (encodeRegister α d m X) := by
  let f := (pairMap α d m).comp (inCell (0 : Fin 2))
  let g := (emb12Hom α (Fin (d^m)) (Fin (d^m))).comp (encodeRegister α d m)
  refine algHom_ext_kron f g ?_ ?_ X
  · intro A
    simp only [f,g,AlgHom.comp_apply,pairMap,inCell,encodeRegister,
      extend_aux,emb12Hom_apply,emb12_aux]
  · intro Y
    simp only [f,g,AlgHom.comp_apply,pairMap,inCell,encodeRegister,extend_site,
      AlgEquiv.toAlgHom_apply,encode_left,emb12Hom_apply,← emb23_auxHom,emb23_site]

lemma pairMap_right (X : PairM α (Cfg d m)) :
    pairMap α d m (inCell (1 : Fin 2) X) =
    emb13 (κ := Fin (d^m)) (encodeRegister α d m X) := by
  let f := (pairMap α d m).comp (inCell (1 : Fin 2))
  let g := (emb13Hom α (Fin (d^m)) (Fin (d^m))).comp (encodeRegister α d m)
  refine algHom_ext_kron f g ?_ ?_ X
  · intro A
    simp only [f,g,AlgHom.comp_apply,pairMap,inCell,encodeRegister,
      extend_aux,emb13Hom_apply,emb13_auxHom,emb12_aux]
  · intro Y
    simp only [f,g,AlgHom.comp_apply,pairMap,inCell,encodeRegister,extend_site,
      AlgEquiv.toAlgHom_apply,encode_right,emb13Hom_apply,emb13_siteHom,emb23_site]

end Kpz.Yangian.Cells
