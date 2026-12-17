import Kpz.ThermalCurrent.VertexOff

/-!
# Partial traces of two commutators

Cyclicity in the auxiliary factor converts a commutator with a
two-factor operator into a commutator on the physical sites.
For a fresh physical site this kills one difference. At the
second difference a commutator remains on each factor.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Kpz.Rows.Finite

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Matrix (α × ι) (α × ι) ℂ} {U Y : Matrix ι ι ℂ}

/-- Register moment with physical matrix coefficients. -/
def vertexMoment (M : Matrix (α × ι) (α × ι) ℂ) :
    Matrix α α ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun X := ptrA (auxHom α ι X * M)
  map_add' X Y := by rw [map_add, Matrix.add_mul, Kpz.Rows.ptrA_add]
  map_smul' z X := by rw [map_smul, smul_mul_assoc, Kpz.Rows.ptrA_smul]; rfl

theorem vertexMoment_apply (X : Matrix α α ℂ) :
    vertexMoment M X = ptrA (auxHom α ι X * M) := rfl

theorem vertexMoment_commute (hm : Commute M (siteHom α ι U)) (X : Matrix α α ℂ) :
    Commute (vertexMoment M X) U := by
  rw [commute_iff_eq,vertexMoment_apply,← ptrA_mul_siteHom,← ptrA_siteHom_mul,
    Matrix.mul_assoc,hm.eq,← Matrix.mul_assoc,aux_site_comm, Matrix.mul_assoc]

theorem vertexMoment_ad (X : Matrix α α ℂ) (U : Matrix ι ι ℂ) :
    ptrA (adM (auxHom α ι X * siteHom α ι U) M) = adM U (vertexMoment M X) := by
  rw [ad_apply,ptrA_sub',← Matrix.mul_assoc M,ptrA_mul_siteHom,
    ← ptrA_aux_mul,aux_site_comm,Matrix.mul_assoc,ptrA_siteHom_mul]
  rfl

theorem vertexMoment_ad_zero (hm : Commute M (siteHom α ι U)) (X : Matrix α α ℂ) :
    ptrA (adM (auxHom α ι X * siteHom α ι U) M) = 0 := by
  rw [vertexMoment_ad]
  exact ad_eq_zero (vertexMoment_commute hm X).symm.eq

theorem vertexMoment_inner (hm : Commute M (siteHom α ι Y)) (X Z : Matrix α α ℂ) :
    vertexMoment (adM (auxHom α ι Z * siteHom α ι Y) M) X =
      Y * vertexMoment M (adM X Z) := by
  have he : adM (auxHom α ι Z * siteHom α ι Y) M =
      siteHom α ι Y * adM (auxHom α ι Z) M := by
    rw [aux_site_comm, ad_apply, Matrix.mul_assoc, ← Matrix.mul_assoc M, hm.eq,
      Matrix.mul_assoc, ← Matrix.mul_sub]
    rfl
  rw [he, vertexMoment_apply, ← Matrix.mul_assoc, aux_site_comm, Matrix.mul_assoc,
    ptrA_siteHom_mul,ad_apply, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ptrA_sub', ← ptrA_aux_mul Z, ← Matrix.mul_assoc,ad_apply,map_sub,
    vertexMoment_apply,vertexMoment_apply,map_mul,map_mul]

theorem vertexMoment_double (hu : Commute M (siteHom α ι U))
    (hy : Commute M (siteHom α ι Y)) (X Z : Matrix α α ℂ) :
    ptrA (adM (auxHom α ι X * siteHom α ι U)
      (adM (auxHom α ι Z * siteHom α ι Y) M)) =
      adM U Y * vertexMoment M (adM X Z) := by
  rw [vertexMoment_ad, vertexMoment_inner hy, ad_mul,
    ad_eq_zero (vertexMoment_commute hu _).symm.eq, Matrix.mul_zero, add_zero]

end Kpz.ThermalCurrent
