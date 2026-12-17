import Kpz.ThermalVertex.Linear
import Kpz.ThermalVertex.Cost

/-!
# An exact linear remainder identity

The first difference of the auxiliary charge equals the average
of its linear approximation before and after the gate. The error
is thus half a first difference of the linear approximation itself.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalVertex

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {A : Rep G α} {V : Rep G (Fin d)} {u t : ℝ} {R : Gate α d}

theorem antisymm (X Y : Mat α) : adM X Y = -adM Y X := by rw [ad_apply,ad_apply,neg_sub]

theorem left_gate (h : GateAt A V u R.R) (a : Fin N) :
    adM R.R (siteL A a) = adM (siteR V a) R.R := by
  have hx := (h.total a).eq
  rw [Matrix.mul_add,Matrix.add_mul] at hx
  rw [ad_apply,ad_apply,sub_eq_sub_iff_add_eq_add,add_comm (siteR V a * R.R)]
  exact hx

theorem left_coupling (A : Rep G α) (V : Rep G (Fin d)) (a : Fin N) :
    adM (pairX A V) (siteL A a) = adM (siteR V a) (pairX A V) := by
  rw [antisymm (siteR V a),pair_ad_left,pair_ad_right]
  simp only [neg_mul,neg_smul,Finset.sum_neg_distrib]

theorem act_aux (A : Rep G α) (v : Fin N → ℝ) :
    auxHom α (Fin d) (A.act v) = ∑ a, (v a:ℂ) • siteL A a := by
  rw [Rep.act,map_sum]
  exact sum_congr rfl fun a _ => map_smul _ _ _

theorem charge_equation (h : GateAt A V u R.R) (v : Fin N → ℝ) :
    (u:ℂ) • adM (auxHom α (Fin d) (A.act v)) R.R =
      jordan (adM (auxHom α (Fin d) (A.act v)) (pairX A V)) R.R := by
  rw [antisymm _ R.R,antisymm _ (pairX A V),act_aux]
  simp only [map_sum,map_smul,left_gate h,left_coupling,smul_neg,Finset.smul_sum,
    smul_comm (u:ℂ) (v _:ℂ),equation h]
  simp only [jordan,Matrix.neg_mul,Matrix.mul_neg,Finset.sum_mul,Finset.mul_sum,
    Matrix.smul_mul,Matrix.mul_smul,smul_neg,← neg_add,Finset.sum_add_distrib,Finset.smul_sum,
    smul_add,smul_comm (Complex.I/2) (v _:ℂ)]

theorem first_equation (h : GateAt A V u R.R) (hu : u ≠ 0)
    (v : Fin N → ℝ) (i : Fin n) :
    (2:ℂ) • adM (auxHom α (Cfg d n) (A.act v)) (R.Rg i) =
      linear A V u v i * R.Rg i + R.Rg i * linear A V u v i := by
  have he := congrArg (thA i) (charge_equation h v)
  simp only [jordan,ad_apply,map_smul,map_add,map_mul,map_sub,thA_aux] at he
  rw [linear_apply,Gate.Rg,Matrix.smul_mul,Matrix.mul_smul,← smul_add,ad_apply,ad_apply]
  have hu' : (u:ℂ) ≠ 0 := by exact_mod_cast hu
  have e := congrArg ((2/(u:ℂ)) • ·) he
  rw [smul_smul,smul_smul,div_mul_cancel₀ _ hu',
    show (2/(u:ℂ))*(Complex.I/2) = Complex.I/(u:ℂ) by ring] at e
  exact e

theorem delta_equation (h : GateAt A V u R.R) (hu : u ≠ 0)
    (v : Fin N → ℝ) (i : Fin n) :
    (2:ℂ) • (vertexDelta R i (auxHom α (Cfg d n) (A.act v)) - linear A V u v i) =
      vertexDelta R i (linear A V u v i) := by
  have he := congrArg ((R.Rg i)ᴴ * ·) (first_equation h hu v i)
  rw [Matrix.mul_smul,ad_apply,Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,
    (R.Rg_unitary i).1,Matrix.one_mul,Matrix.mul_add,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,(R.Rg_unitary i).1,Matrix.one_mul] at he
  rw [vertexDelta_apply,vertexDelta_apply,smul_sub,he,two_smul]
  abel

end Kpz.ThermalVertex
