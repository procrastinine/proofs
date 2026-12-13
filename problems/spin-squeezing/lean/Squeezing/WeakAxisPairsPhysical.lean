module

public import Squeezing.WeakAxisPairsCreate

@[expose] public section

/-!
# The conditioned physical spin and the reversal currents

The usual raising and lowering matrices in the x basis differ from the
removal and addition matrices only by phases. Their equal sum and
difference give bounds on the two conditioned transverse observables.
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} {b : ℕ} {g a h : ℝ} {v w : Space N}

namespace Pairs
open Radius (occ occ_star occ_eval occ_sq occ_nn occ_commute number number_eval number_nn move)
open GibbsSymmetry (mul_scalar scalar_mul)
variable {W : Mat N} {i j k l : Fin N} {ℓ : ℝ}


theorem erase_sub (j : Fin N) : star (erase j) - erase j = (2*I:ℂ) • site Y j := by
  have he := Radius.ad_count_site (1:Mat N) Z j j
  rw [Radius.count_id,Matrix.one_apply_eq,Complex.ofReal_one,one_smul,ad_eq,ad_eq,
    (site_relations j).xz,neg_neg] at he
  rw [erase_star,erase,←smul_sub (2:ℂ) (occ j * site Z j),he,smul_smul]

theorem raising (j : Fin N) : site Y j + I • site Z j = I • erase j := by
  have hh : erase j = site Z j - I • site Y j := by
    have he : (2:ℂ) • erase j =
        (2:ℂ) • site Z j - (2*I:ℂ) • site Y j := by
      rw [←erase_sub,←erase_sum]
      module
    apply smul_right_injective (Op N) (by norm_num : (2:ℂ) ≠ 0)
    change (2:ℂ) • erase j = (2:ℂ) • (site Z j - I • site Y j)
    rw [he]
    module
  rw [hh,smul_sub,smul_smul I I,Complex.I_mul_I]
  module

def conditioned (W : Mat N) (S : Single) :=
  ∑ i, ∑ j, (W i j:ℂ) • (occ i * site S j)

theorem regroup (W : Mat N) (S : Single) :
    conditioned W S = ∑ j, indicator W j * site S j := by
  simp only [conditioned,indicator,sum_mul,scalar_mul]
  rw [sum_comm]

theorem piece_factor (hw : Regular W) (i : Fin N) :
    star (piece W i) = indicator W i * star (erase i) := by
  rw [piece_star,indicator_create,hw.hollow,Complex.ofReal_zero,zero_smul ℂ (star (erase i)),
    add_zero]

theorem axial (hw : Regular W) :
    (2:ℂ) • conditioned W Z = remove W + star (remove W) := by
  rw [regroup,remove_sum,star_sum_op,←sum_add_distrib,smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [piece_factor hw,piece,←mul_add,erase_sum,mul_scalar]

theorem planar (hw : Regular W) :
    (2*I:ℂ) • conditioned W Y = star (remove W) - remove W := by
  rw [regroup,remove_sum,star_sum_op,←sum_sub_distrib,smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [piece_factor hw,piece,←mul_sub,erase_sub,mul_scalar]

theorem sum_norms (hw : Regular W) (v : Space N) :
    ‖conditioned W Y v‖^2 + ‖conditioned W Z v‖^2 ≤
      expval ((number N-1)*close W) v + 3/2*expval (number N) v := by
  have hy := congrArg (fun A : Op N => ‖A v‖^2) (planar hw)
  have hz := congrArg (fun A : Op N => ‖A v‖^2) (axial hw)
  simp only [smul_apply,sub_apply,norm_smul,norm_mul,Complex.norm_ofNat,Complex.norm_I,
    mul_one,norm_sub_sq (𝕜:=ℂ)] at hy
  simp only [smul_apply,add_apply,norm_smul,Complex.norm_ofNat,norm_add_sq (𝕜:=ℂ)] at hz
  rw [←inner_conj_symm, RCLike.re_to_complex,Complex.conj_re] at hy
  rw [RCLike.re_to_complex] at hz
  linarith only [hy,hz,create_bound_total hw v,remove_bound hw v]

end Pairs
end Squeezing.WeakAxis
