import Kpz.ThermalCurrent.VertexShiftLift

/-!
# Restriction of a half-space test to an included register algebra
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
open Filter Topology

namespace Kpz.ThermalTransport

variable {d n k l s r t : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d} [NeZero d] {η : Bond d} {β : ℝ}

namespace Auxiliary


open Laurent

variable [Nonempty α] [Nonempty γ]

def pullRegister (f : Emb α γ) (Z : Mat γ) : Mat α :=
  (Fintype.card α : ℂ) • Matrix.of fun i j => ntr (f (Matrix.single j i 1) * Z)

lemma pullRegister_test (f : Emb α γ) (Z : Mat γ) (X : Mat α) :
    ntr (X * pullRegister f Z) = ntr (f X * Z) := by
  have hc : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hs (i j : α) (z : ℂ) :
      ntr (Matrix.single i j z * pullRegister f Z) = ntr (f (Matrix.single i j z) * Z) := by
    rw [pullRegister,Matrix.mul_smul,ntr_smul,ntr,mul_inv_cancel_left₀ hc,
      Matrix.trace_single_mul,Matrix.of_apply,smul_eq_mul,← ntr_smul,← Matrix.smul_mul,
      ← map_smul,Matrix.smul_single,smul_eq_mul,mul_one]
  rw [Matrix.matrix_eq_sum_single X]
  simp only [Finset.sum_mul,ntr_sum,map_sum,hs]

lemma pullRegister_comm (f : Emb α γ) {Z : Mat γ} {Y : Mat α}
    (h : f Y * Z = Z * f Y) : Y * pullRegister f Z = pullRegister f Z * Y := by
  have hh (X : Mat α) :
      ntr (X * (Y * pullRegister f Z)) = ntr (X * (pullRegister f Z * Y)) := by
    rw [← Matrix.mul_assoc,pullRegister_test,map_mul,Matrix.mul_assoc,h,
      ← Matrix.mul_assoc,ntr_mul_comm _ (f Y),← Matrix.mul_assoc,← map_mul,
      ← pullRegister_test,Matrix.mul_assoc,ntr_mul_comm Y,Matrix.mul_assoc]
  ext i j
  have hc : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ht := hh (Matrix.single j i 1)
  rwa [ntr,ntr,mul_right_inj' (inv_ne_zero hc),Matrix.trace_single_mul,
    Matrix.trace_single_mul,one_smul,one_smul] at ht

lemma pullRegister_gibbs (f : Emb α γ) (H X : Mat α) (Z : Mat γ) (β : ℝ) :
    gibbs (f H) β (Z * f X) = gibbs H β (pullRegister f Z * X) := by
  rw [gibbs_ntr,gibbs_ntr,show weight (f H) β = f (weight H β) from
      weight_hom f.toAlgHom H β,show ntr (f (weight H β)) = ntr (weight H β) from
      ntr_hom f.toAlgHom _,← Matrix.mul_assoc,ntr_mul_comm _ (f X),
      ← Matrix.mul_assoc,← map_mul,← pullRegister_test,Matrix.mul_assoc,
      ntr_mul_comm X,Matrix.mul_assoc]

lemma Half.pull {Z : Joint γ d n} {b : Bool}
    (h : Half b k Z) (f : Emb α γ) : Half b k (pullRegister (extendStar _ f) Z) := by
  intro j hj u v
  have hh := h j hj u v
  rw [SU_E] at hh
  rw [SU_E]
  exact (pullRegister_comm (extendStar _ f) (Z:=Z) (Y:=siteHom α _ _)
    (by rw [extendStar_site]; exact hh.symm)).symm

end Auxiliary
end Kpz.ThermalTransport
