import Kpz.Profile.WaveContactSharp
import Kpz.Profile.ScatterPairCharge
import Kpz.Profile.WaveContactContraction
import Kpz.Profile.WaveContactTensor
import Kpz.Profile.ScatterCollision

/-!
# Dimension dependence of the probe estimate

The exchange preserves the total spin. Both blocks in the
matrix discrepancy therefore transform under the same action,
so contraction with a normalized probe costs a bounded factor.
-/

noncomputable section

open Matrix Kpz.CurrentBound Kpz.Lax Kpz.Rows.Gate
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.Cut.Contact

open Scatter RectangleModule

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ] {d : ℕ} [NeZero d]
    {a b s t : ℕ} {q : Matrix (Fin d) (Fin d) ℂ} {u v : ℝ}


omit [Nonempty ι] [NeZero d] in
lemma conjugate_covariant {Z A : Ward.Tensor ι d} {U W : Matrix ι ι ℂ}
    (h : Brackets Z A) (hu : W * U = 1) (hz : conjugatedBlock W U Z = Z) :
    Brackets Z (conjugatedBlock W U A) := by
  have hf (i j : Fin d) : W * Z i j * U = Z i j := congrArg (fun L => L i j) hz
  have hv := mul_eq_one_comm.mp hu
  have hp (M N : Matrix ι ι ℂ) : W * (M*N) * U = W*M*U * (W*N*U) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U W,hv,Matrix.one_mul]
  intro i j k l
  have he := congrArg (fun M => W*M*U) (h i j k l)
  rw [Matrix.mul_sub,Matrix.sub_mul,hp,hp,hf,Matrix.mul_sub,Matrix.sub_mul,
    mul_ite,mul_ite,ite_mul,ite_mul,Matrix.mul_zero,Matrix.zero_mul] at he
  exact he

lemma change_covariant {X Y : Ward.Tensor ι d} {U : Matrix ι ι ℂ}
    (hx : Brackets X X) (hy : Brackets Y Y) (hi : Independent X Y)
    (hu : Uᴴ * U = 1)
    (he : ∀ z : ℂ, Intertwines U (spectralFactor X u z * spectralFactor Y v z)
      (spectralFactor Y v z * spectralFactor X u z)) :
    Brackets (X+Y) (conjugatedBlock Uᴴ U X - Y) := by
  have hxy : conjugatedBlock Uᴴ U (X+Y) = X+Y := by
    apply flatten.injective
    rw [conjugatedBlock_flatten,map_add,Matrix.mul_assoc,← (exchange_flatten he).total,
      ← Matrix.mul_assoc,← map_mul,hu,map_one,Matrix.one_mul]
  exact (conjugate_covariant (product_bracket_left hx hi) hu hxy).sub
    (by rw [add_comm]; exact product_bracket_left hy hi.symm)

lemma probe_sharp (R : RectangleModule ι d a s) (S : RectangleModule κ d b t)
    (ha : a ≤ d) (hb : b ≤ d) (hd : 2 ≤ d)
    (ht : trace q = 0) (hq : trace (qᴴ*q) = d)
    {U : unitaryGroup (ι × κ) ℂ} (he : (R.evaluation ha).Exchanges (S.evaluation hb) u v U) :
    let A := flatten ((auxHom ι κ).mapMatrix R.centered)
    let B := flatten ((siteHom ι κ).mapMatrix S.centered)
    let W := auxHom (ι × κ) (Fin d) U.val
    normalizedHS (U.valᴴ * auxHom ι κ (R.action q) * U.val - siteHom ι κ (S.action q))^2 ≤
      2 * normalizedHS (Wᴴ*A*W - B)^2 := by
  have h := change_covariant ((R.evaluation ha).bracket.extend (auxHom ι κ))
    ((S.evaluation hb).bracket.extend (siteHom ι κ))
    (fun i j k l => aux_site_comm (R.centered i j) (S.centered k l))
    (UnitaryGroup.star_mul_self U) (u:=u) (v:=v) he.2
  have hm := Ward.contraction_sharp h (diagonalAction_star
    (twoPoint_adjoint (R.centered_quadratic ha)) (twoPoint_adjoint (S.centered_quadratic hb)))
    hd ht hq
  change normalizedHS (contract q
    (conjugatedBlock U.valᴴ U.val ((auxHom ι κ).mapMatrix R.centered) -
      (siteHom ι κ).mapMatrix S.centered))^2 ≤ (d:ℝ)^2/((d:ℝ)^2-1) *
    normalizedHS (flatten (conjugatedBlock U.valᴴ U.val ((auxHom ι κ).mapMatrix R.centered) -
      (siteHom ι κ).mapMatrix S.centered))^2 at hm
  rw [contract_sub,conjugatedBlock_contract,contract_map,contract_map,
    centered_contract R ht,centered_contract S ht,map_sub,conjugatedBlock_flatten,
    ← conjTranspose_auxHom] at hm
  refine hm.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  rw [div_le_iff₀ (by nlinarith : 0 < (d:ℝ)^2-1)]
  nlinarith

end Kpz.Profile.Cut.Contact
