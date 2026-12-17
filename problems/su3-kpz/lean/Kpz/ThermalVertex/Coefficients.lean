import Kpz.ThermalVertex.Commutation
import Kpz.ThermalVertex.SiteAlgebra
import Kpz.Rows.GateRow

/-!
# The register coefficients of a gate at two distinct sites

A commutator of two register coefficients is a single matrix block
of the two-site commutator, with the physical indices fixed. Taking
the block cannot increase the operator norm.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalVertex

variable {N d n : ℕ} {G : LieAlg N} {α κ : Type} [Fintype α] [DecidableEq α]
    [Fintype κ] [DecidableEq κ]

def entry (x y : κ) : PairM α κ →ₗ[ℂ] Mat α where
  toFun M := Matrix.of fun a b => M (a,x) (b,y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α] in
theorem entry_apply (x y : κ) (M : PairM α κ) (a b : α) : entry x y M a b = M (a,x) (b,y) := rfl

theorem norm_entry [Nonempty α] (x y : κ) (M : PairM α κ) : ‖entry x y M‖ ≤ ‖M‖ := by
  let F : PairM α κ →⋆ₐ[ℂ] PairM κ α :=
    { (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.prodComm α κ)).toAlgHom with
      map_star' := fun _ => rfl }
  exact (norm_block (F M) x y).trans (NonUnitalStarAlgHom.norm_apply_le F M)

theorem entries (M : PairM α (Fin d)) :
    M = ∑ p : Fin d × Fin d, auxHom α (Fin d) (entry p.1 p.2 M) *
      siteHom α (Fin d) (eu p.1 p.2) := by
  simp_rw [← tensor_product]
  ext ⟨a,i⟩ ⟨b,j⟩
  simp [Matrix.sum_apply,Fintype.sum_prod_type,entry_apply,eu_apply,ite_and]

theorem place_entries (M : PairM α (Fin d)) (i : Fin n) :
    thA i M = ∑ p : Fin d × Fin d, auxHom α (Cfg d n) (entry p.1 p.2 M) *
      siteHom α (Cfg d n) (loc i (eu p.1 p.2)) := by
  conv_lhs => rw [entries M]
  simp only [map_sum,map_mul,thA_aux,thA_site]

theorem placed_block (M : PairM α (Fin d)) (i : Fin n) (a b : α) :
    block a b (thA i M) = loc i (block a b M) := rfl

theorem pair_entry [NeZero d] (x y z w : Fin d) (M U : PairM α (Fin d)) :
    entry ![x,z] ![y,w] (adM (thA (0 : Fin 2) M) (thA (1 : Fin 2) U)) =
      adM (entry x y M) (entry z w U) := by
  ext a b
  change block a b (adM _ _) ![x,z] ![y,w] = _
  rw [ad_apply,map_sub,block_mul,block_mul,Matrix.sub_apply,Matrix.sum_apply,Matrix.sum_apply,
    ad_apply,Matrix.sub_apply,Matrix.mul_apply,Matrix.mul_apply]
  congr 1
  · refine sum_congr rfl fun c _ => ?_
    rw [placed_block,placed_block,loc0_mul_loc1,tpv,Fin.prod_univ_two]
    rfl
  · refine sum_congr rfl fun c _ => ?_
    rw [placed_block,placed_block,loc_comm (by decide : (1:Fin 2) ≠ 0),loc0_mul_loc1,
      tpv,Fin.prod_univ_two,mul_comm]
    rfl


theorem adjoint_commutator [Nonempty α] {M : Mat α} (h₁ : Mᴴ * M = 1)
    (h₂ : M * Mᴴ = 1) (U : Mat α) : ‖adM Mᴴ U‖ ≤ ‖adM M U‖ := by
  have he : adM Mᴴ U = -(Mᴴ * adM M U * Mᴴ) := by
    rw [ad_apply,ad_apply,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc Mᴴ M,
      h₁,Matrix.one_mul,← Matrix.mul_assoc Mᴴ U,Matrix.mul_assoc (Mᴴ * U),h₂,
      Matrix.mul_one,neg_sub]
  rw [he,norm_neg]
  refine (norm_mul_le _ _).trans ?_
  rw [l2_opNorm_conjTranspose,norm_unitary h₁,mul_one]
  exact (norm_mul_le _ _).trans_eq (by rw [l2_opNorm_conjTranspose,norm_unitary h₁,one_mul])

theorem entry_commutator [NeZero d] [Nonempty α] (R : Gate α d) (x y z w : Fin d) :
    ‖adM (entry x y R.Rᴴ) (entry z w R.R)‖ ≤ ‖adM (R.Rg (0 : Fin 2)) (R.Rg 1)‖ := by
  rw [← pair_entry,thA_conjTranspose]
  exact (norm_entry _ _ _).trans
    (adjoint_commutator (R.Rg_unitary _).1 (R.Rg_unitary _).2 _)

end Kpz.ThermalVertex
