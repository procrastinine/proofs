import Kpz.Profile.WaveRectangleRows
import Kpz.Profile.ScatterCollision
import Kpz.Profile.ScatterSites
import Kpz.Rows.Commute

/-!
# Commutation for arbitrary real rectangular rows

A unitary exchange of the auxiliary representations gives the
one-site interchange relation after flattening the physical blocks.
The finite-interval train argument then applies at all rapidities,
including coincident rapidities.
-/
noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}


variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
  {a b s t : ℕ}

omit [NeZero d] in
lemma first_factor (X : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)) (u : ℂ) :
    eA1 τ d (flatten (spectralFactor X u 0)) =
      flatten (spectralFactor ((auxHom ι τ).mapMatrix X) u 0) := by
  have he (Y : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)) :
      eA1 τ d (flatten Y) = flatten ((auxHom ι τ).mapMatrix Y) := by
    ext ⟨⟨x,y⟩,i⟩ ⟨⟨x',y'⟩,j⟩
    rw [eA1_apply,flatten_apply]
    change _ = (auxHom ι τ (Y i j)) (x,y) (x',y')
    simp [auxHom_apply,Matrix.one_apply]
  rw [he,spectralFactor,map_add,map_smul,map_one,map_smul]
  rfl

omit [NeZero d] in
lemma last_factor (X : Matrix (Fin d) (Fin d) (Matrix τ τ ℂ)) (u : ℂ) :
    eB1 ι d (flatten (spectralFactor X u 0)) =
      flatten (spectralFactor ((siteHom ι τ).mapMatrix X) u 0) := by
  have he (Y : Matrix (Fin d) (Fin d) (Matrix τ τ ℂ)) :
      eB1 ι d (flatten Y) = flatten ((siteHom ι τ).mapMatrix Y) := by
    ext ⟨⟨x,y⟩,i⟩ ⟨⟨x',y'⟩,j⟩
    rw [eB1_apply,flatten_apply]
    change _ = (siteHom ι τ (Y i j)) (x,y) (x',y')
    simp [siteHom_apply,Matrix.one_apply,mul_comm]
  rw [he,spectralFactor,map_add,map_smul,map_one,map_smul]
  rfl

variable [Nonempty ι] [Nonempty τ]

theorem realGate_commute (R : RectangleModule ι d a s) (B : RectangleModule τ d b t)
    (hS : IsDefiningSU S) (ha : a ≤ d) (hb : b ≤ d)
    (ha₁ : 1 ≤ a) (hb₁ : 1 ≤ b) (u v : ℝ) :
    Commute (R.realGate S hS ha ha₁ u).Trow (B.realGate S hS hb hb₁ v).Trow := by
  obtain ⟨V,_,hv⟩ := (R.evaluation ha).exists_exchange (B.evaluation hb) u v
  have h := (hv 0).flatten_eq
  rw [map_mul,map_mul] at h
  refine Trow_comm_of_TcU _ _ fun r Y =>
    TcU_comm_of_interchange _ _ V.val V.property.1 V.property.2 ?_ r Y
  have hu : V.val * V.valᴴ = 1 := V.property.2
  rw [R.realGate_R,B.realGate_R,R.rof,B.rof,map_smul,map_smul,first_factor,last_factor,
    smul_mul_smul_comm,smul_mul_smul_comm,Matrix.mul_smul,Matrix.smul_mul]
  change auxHom _ _ _ * (flatten (spectralFactor ((auxHom ι τ).mapMatrix R.centered) u 0) *
      flatten (spectralFactor ((siteHom ι τ).mapMatrix B.centered) v 0)) =
    (flatten (spectralFactor ((siteHom ι τ).mapMatrix B.centered) v 0) *
      flatten (spectralFactor ((auxHom ι τ).mapMatrix R.centered) u 0)) * auxHom _ _ _ at h
  rw [h,Matrix.mul_assoc _ (auxHom _ _ _),← map_mul (auxHom _ _),hu,map_one,Matrix.mul_one,mul_comm]

theorem rectangular_commute (hS : IsDefiningSU S) (i j : RowIndex d) (u v : ℝ) :
    Commute (rectangularRows S hS i u) (rectangularRows S hS j v) :=
  realGate_commute (exteriorRectangle (row_height i) (i.2+1))
    (exteriorRectangle (row_height j) (j.2+1)) hS (row_height i) (row_height j)
    (Nat.succ_pos _) (Nat.succ_pos _) u v

end Kpz.Profile.Cut
