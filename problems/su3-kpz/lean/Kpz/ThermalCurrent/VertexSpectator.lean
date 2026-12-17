import Kpz.ThermalCurrent.VertexCommute

/-!
# Spectator registers in a partial expectation

Adding an independent register is norm contractive and commutes
with taking the expectation of all physical sites.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Kpz.Rows.Finite

variable {γ : Type} [Fintype γ] [DecidableEq γ]

theorem norm_eA2 (γ : Type) [Fintype γ] [DecidableEq γ] (X : Joint α d n) :
    ‖eA2 γ X‖ ≤ ‖X‖ := by
  let L : Joint α d n →⋆ₐ[ℂ] Joint (α × γ) d n :=
    { eA2 γ with map_star' := fun Y => eA2_conjTranspose Y }
  exact NonUnitalStarAlgHom.norm_apply_le L X

theorem norm_eB2 (α : Type) [Fintype α] [DecidableEq α] (X : Joint γ d n) :
    ‖eB2 α X‖ ≤ ‖X‖ := by
  let L : Joint γ d n →⋆ₐ[ℂ] Joint (α × γ) d n :=
    { eB2 α with map_star' := fun Y => eB2_conjTranspose Y }
  exact NonUnitalStarAlgHom.norm_apply_le L X

theorem commute_eB2 (X : Joint γ d n) (B : Matrix α α ℂ) :
    Commute (eB2 α X) (auxHom (α × γ) _ (auxHom α γ B)) := by
  refine kron_induction (eB2 α) (fun M => Commute M (auxHom (α × γ) _ (auxHom α γ B)))
    (Commute.zero_left _) (fun _ _ hx hy => hx.add_left hy) (fun z _ hx => hx.smul_left z)
    (fun D Y => ?_) X
  rw [eB2_aux,eB2_site]
  exact (Commute.map (show Commute (siteHom α γ D) (auxHom α γ B) from
    (aux_site_comm _ _).symm) (auxHom (α × γ) _)).mul_left
    (show Commute (siteHom (α × γ) _ Y) _ from (aux_site_comm _ _).symm)

theorem commute_eA2 (X : Joint α d n) (B : Matrix γ γ ℂ) :
    Commute (eA2 γ X) (auxHom (α × γ) _ (siteHom α γ B)) := by
  refine kron_induction (eA2 γ) (fun M => Commute M (auxHom (α × γ) _ (siteHom α γ B)))
    (Commute.zero_left _) (fun _ _ hx hy => hx.add_left hy) (fun z _ hx => hx.smul_left z)
    (fun D Y => ?_) X
  rw [eA2_aux,eA2_site]
  exact (Commute.map (show Commute (auxHom α γ D) (siteHom α γ B) from
    aux_site_comm _ _) (auxHom (α × γ) _)).mul_left
    (show Commute (siteHom (α × γ) _ Y) _ from (aux_site_comm _ _).symm)

theorem contract_site (α : Type) [Fintype α] [DecidableEq α] (P X : Obs d n) :
    contract P (siteHom α _ X) = ntr (P * X) • (1 : Matrix α α ℂ) := by
  ext a b
  rw [contract_apply,block_site,mul_smul_comm,ntr_smul, Matrix.smul_apply]
  exact mul_comm _ _

theorem contract_eA2 (γ : Type) [Fintype γ] [DecidableEq γ] (P : Obs d n) (X : Joint α d n) :
    contract P (eA2 γ X) = auxHom α γ (contract P X) := by
  ext ⟨a,b⟩ ⟨a',b'⟩
  have he : block (a,b) (a',b') (eA2 γ X) =
      (if b = b' then (1:ℂ) else 0) • block a a' X := by
    ext v w
    rw [block_apply,eA2_apply,Matrix.smul_apply,block_apply]
    exact mul_comm _ _
  rw [contract_apply,he,mul_smul_comm,ntr_smul,auxHom_apply,kronecker_apply,
    contract_apply,Matrix.one_apply]
  exact mul_comm _ _

theorem contract_eB2 (α : Type) [Fintype α] [DecidableEq α] (P : Obs d n) (X : Joint γ d n) :
    contract P (eB2 α X) = siteHom α γ (contract P X) := by
  ext ⟨a,b⟩ ⟨a',b'⟩
  have he : block (a,b) (a',b') (eB2 α X) =
      (if a = a' then (1:ℂ) else 0) • block b b' X := by
    ext v w
    rw [block_apply,eB2_apply,Matrix.smul_apply,block_apply]
    exact mul_comm _ _
  rw [contract_apply,he,mul_smul_comm,ntr_smul,siteHom_apply,kronecker_apply,
    contract_apply,Matrix.one_apply]

end Kpz.ThermalCurrent
