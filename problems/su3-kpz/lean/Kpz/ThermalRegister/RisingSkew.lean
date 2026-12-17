import Kpz.ThermalRegister.RisingDefect
import Kpz.ThermalRegister.RisingBasis

/-!
# A fresh trace of the skew product

When the input is independent of the local site, the skew product
with a single letter can be computed using only its linear spin
projection. In particular all higher local components disappear.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent.Sparse

variable {α ι : Type} [Fintype α] [DecidableEq α] {n d : ℕ}
    {T : ι → Joint α d n} {g ε r q M L D K : ℝ} {i : Fin n} {X Y Z : Joint α d n}

lemma skew_monomial [NeZero d] (hf : (SU α i).Comm Y) (A : Joint α d n) (L : Mat α) (q : One d) :
    (SU α i).ptr (skewProduct A (auxHom α _ L * siteHom α _ (loc i q)) Y) =
    skewProduct ((SU α i).ptr (siteHom α _ (loc i q) * A)) (auxHom α _ L) Y := by
  have hL := SU_comm_auxHom (d:=d) i L
  have hm : (SU α i).Comm (adM (auxHom α _ L) Y) :=
    MU.comm_sub _ (MU.comm_mul _ hL hf) (MU.comm_mul _ hf hL)
  have he : adM (auxHom α _ L * siteHom α _ (loc i q)) Y =
      adM (auxHom α _ L) Y * siteHom α _ (loc i q) := by
    simp only [ad_apply,Matrix.sub_mul,Matrix.mul_assoc,SU_comm_siteHom hf]
  have ha : siteHom α _ (loc i q) * adM A Y = adM (siteHom α _ (loc i q) * A) Y := by
    simp only [ad_apply,Matrix.mul_sub,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Y,SU_comm_siteHom hf,Matrix.mul_assoc]
  rw [skewProduct,skewProduct,MU.ptr_sub,he,← Matrix.mul_assoc,cycle_site,
    ← Matrix.mul_assoc,ha,MU.ptr_mul_right _ hL,Matrix.mul_assoc,
    MU.ptr_mul_left _ hm,ad_apply,ad_apply,MU.ptr_sub,
    MU.ptr_mul_left _ hf,MU.ptr_mul_right _ hf,ad_apply]

lemma skew_linear {κ : Type} [Fintype κ] (A Y : Joint α d n)
    (z : ℂ) (B : κ → Joint α d n) :
    skewProduct A ((∑ a, B a) + z • 1) Y =
      (∑ a, skewProduct A (B a) Y) + z • adM A Y := by
  simp only [skewProduct,ad_apply,Finset.mul_sum,Finset.sum_mul,
    Finset.sum_sub_distrib,Matrix.mul_add,Matrix.add_mul,Matrix.sub_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul,smul_sub]
  abel

lemma skew_sub (A X Y Z : Joint α d n) (u v : ℂ) :
    skewProduct A (u • X - v • Z) Y =
      u • skewProduct A X Y - v • skewProduct A Z Y := by
  simp only [skewProduct,ad_apply,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_smul,Matrix.smul_mul,smul_sub]
  abel

lemma skew_smul (A X Y : Joint α d n) (z : ℂ) :
    skewProduct (z • A) X Y = z • skewProduct A X Y := by
  rw [skewProduct,ad_smul_left,Matrix.smul_mul,Matrix.mul_smul,← smul_sub]
  rfl

end Kpz.ThermalCurrent.Sparse

