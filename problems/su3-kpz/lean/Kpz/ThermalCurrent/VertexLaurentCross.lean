import Kpz.ThermalCurrent.VertexLaurentShift

/-!
# Formal interchange of two quadratic rows

In a crossing with a new row the old row is centered, but the fresh
row can remain quadratic. This asymmetry is what makes the identities
at arbitrarily high order depend only on the two preceding orders.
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

open PowerSeries (C)


abbrev liftL (α β δ : Type) [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [Fintype δ] [DecidableEq δ] :=
  PowerSeries.map (Mixed.left α β δ).toRingHom

abbrev liftR (α β δ : Type) [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [Fintype δ] [DecidableEq δ] :=
  PowerSeries.map (Mixed.right α β δ).toRingHom

def Crosses (M : PairM α β) (F : Row α δ) (H : Row β δ) : Prop :=
  C (firstTwo α β δ M) * liftL α β δ F * liftR α β δ H =
    liftR α β δ H * liftL α β δ F * C (firstTwo α β δ M)

lemma Crosses.one (H : Row β δ) : Crosses (1 : PairM α β) 1 H := by
  simp [Crosses]

private lemma evaluate {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (f : Mat α →ₐ[ℂ] Mat β) (D Z : Mat α) (y : ℝ) :
    Formal.atShift (f D) (f Z) y = f (Formal.atShift D Z y) := by
  simp only [Formal.atShift,map_add,map_smul,map_one]

variable {P : Quadratic V α s h} {Q : Quadratic V β t h} {M : PairM α β}
    {u w x y : ℝ}

lemma numerator_crosses (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hx : w*x = s) (hy : w*y = t)
    (hm : ∀ z : ℝ, emb12 M * emb13 (P.L (u*s+z)) * emb23 (Q.L (u*t+z)) =
      emb23 (Q.L (u*t+z)) * emb13 (P.L (u*s+z)) * emb12 M) :
    Crosses M (numerator P u x) (numerator Q u y) := by
  unfold Crosses numerator liftL liftR
  rw [Formal.map_quad,Formal.map_quad]
  apply Formal.interpolate
  intro z
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,evaluate,
    at_shift P u x hs hx,at_shift Q u y ht hy]
  apply (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.prodAssoc α β (Fin d))).injective
  simp only [map_mul,map_smul,as_first,as_left,as_right,
    Matrix.smul_mul,Matrix.mul_smul,hm (w*z)]

lemma normalized_crosses (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hx : w*x = s) (hy : w*y = t)
    (hm : ∀ z : ℝ, emb12 M * emb13 (P.L (u*s+z)) * emb23 (Q.L (u*t+z)) =
      emb23 (Q.L (u*t+z)) * emb13 (P.L (u*s+z)) * emb12 M) :
    Crosses M (normalized P u x) (numerator Q u y) := by
  have he := numerator_crosses hs ht hx hy hm
  rw [← remove_offset] at he
  unfold Crosses liftL at he ⊢
  simp only [map_mul,Formal.map_linear,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
    map_smul,map_one] at he
  exact Formal.remove_linear ((x:ℂ)*offset s h u) he

end Laurent
end Kpz.ThermalCurrent
