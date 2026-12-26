import Kpz.Fluctuation.Forget
import Kpz.Profile.ScatterMomentLag

/-!
# The rectangular register on all matrix units

The row charge equation for a traceless Hermitian matrix extends
by linearity to all traceless matrices. Subtracting the scalar part
of a matrix unit gives a centred register with the same conservation
equation as the full matrix unit.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]

open Kpz.Profile Kpz.Profile.Optical Kpz.Profile.Scatter Kpz.Profile.Scatter.RectangleModule

variable {a s m : ℕ} {S : Kpz.LaxFamily.Setting m d}
  (R : RectangleModule α d a s) (hS : IsDefiningSU S) (ha₁ : 1 ≤ a) (ha : a < d)

section
variable {U : Gate α d} {x y : Mat α} {p q : Mat (Fin d)} {l : ℂ}

omit [Nonempty α] [NeZero d] in
lemma charge_add (hx : U.ChargeGate x p l) (hy : U.ChargeGate y q l) :
    U.ChargeGate (x+y) (p+q) l where
  comm := by
    rw [map_add,map_add,add_add_add_comm]
    exact hx.comm.add_right hy.comm
  contract := by
    rw [map_add,Matrix.mul_add,Matrix.add_mul,ptrS_add,hx.contract,hy.contract,smul_add]

omit [Nonempty α] [NeZero d] in
lemma charge_scale (hx : U.ChargeGate x p l) (c : ℂ) :
    U.ChargeGate (c • x) (c • p) l where
  comm := by rw [map_smul,map_smul,← smul_add]; exact hx.comm.smul_right _
  contract := by
    rw [map_smul,Matrix.mul_smul,Matrix.smul_mul,ptrS_smul,hx.contract,smul_comm]

omit [Nonempty α] [NeZero d] in
lemma charge_scalar (hx : U.ChargeGate x p l) (c : ℂ) : U.ChargeGate x (p + c • 1) l where
  comm := by
    rw [map_add,map_smul,map_one,← add_assoc]
    exact hx.comm.add_right ((Commute.one_right U.R).smul_right _)
  contract := hx.contract

end

lemma complex_charge {q : Mat (Fin d)} (ht : trace q = 0) (u : ℝ) :
    (R.realGate S hS ha.le ha₁ u).ChargeGate (R.action q) q
      ((1-1/rowDenom a s u : ℝ) : ℂ) := by
  let A := q + qᴴ
  let B := Complex.I • (q - qᴴ)
  have hA : Aᴴ = A := by rw [show A = _ from rfl,conjTranspose_add,conjTranspose_conjTranspose,add_comm]
  have hB : Bᴴ = B := by
    unfold B
    rw [conjTranspose_smul,Complex.star_def,Complex.conj_I,conjTranspose_sub,
      conjTranspose_conjTranspose,neg_smul,← smul_neg,neg_sub]
  have ha₀ : trace A = 0 := by simp [A,trace_conjTranspose,ht]
  have hb₀ : trace B = 0 := by simp [B,trace_conjTranspose,ht]
  have he : (2:ℂ)⁻¹ • (A + (-Complex.I) • B) = q := by
    unfold A B
    rw [smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul,
      add_add_sub_cancel,← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  have h := charge_scale (charge_add (row_charge R hS ha₁ ha hA ha₀ u)
    (charge_scale (row_charge R hS ha₁ ha hB hb₀ u) (-Complex.I))) (2:ℂ)⁻¹
  rw [← map_smul,← map_add,← map_smul,he] at h
  exact h

def generators : Colours α d := fun i j => R.action (eu i j - ntr (eu i j) • 1)

lemma charge_unit (u : ℝ) (i j : Fin d) :
    (R.realGate S hS ha.le ha₁ u).ChargeGate (generators R i j) (eu i j)
      ((1-1/rowDenom a s u : ℝ) : ℂ) := by
  have hd : (d:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have ht : trace (eu i j - ntr (eu i j) • 1) = 0 := by
    rw [trace_sub,trace_smul,trace_one,ntr,Fintype.card_fin,smul_eq_mul]
    field_simp
    ring
  have h := charge_scalar (complex_charge R hS ha₁ ha ht u) (ntr (eu i j))
  rwa [sub_add_cancel] at h

end Kpz.Fluctuation
