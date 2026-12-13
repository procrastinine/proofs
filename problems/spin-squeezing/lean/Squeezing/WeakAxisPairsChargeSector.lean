module

public import Squeezing.WeakAxisPairsCharge

@[expose] public section

/-!
# Conditional spin changes in the charge sectors

The charge of a vector with ℓ down spins is N/2−ℓ. No assumption on
its total spin is needed for the bounds below.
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


open ProductEnergy.Collective (quarter quarter_unitary quarter_commute quarter_x)
open Velocity


variable {r : ℕ} {A B : Op N}

theorem quarter_star (h : quarter N * A = B * quarter N) :
    quarter N * star A = star B * quarter N := by
  have he := congrArg star h
  rw [star_mul (quarter N) A,star_mul B (quarter N)] at he
  have hu : quarter N * star (quarter N) = 1 := (quarter_unitary N).2
  have hv : star (quarter N) * quarter N = 1 := (quarter_unitary N).1
  calc
    _ = quarter N * (star A * star (quarter N)) * quarter N := by
      rw [mul_assoc,mul_assoc,hv,mul_one]
    _ = _ := by rw [he,←mul_assoc (quarter N),hu,one_mul]

theorem quarter_inner (v w : Space N) :
    ⟪quarter N v,quarter N w⟫_ℂ = ⟪v,w⟫_ℂ := by
  have hu : star (quarter N) * quarter N = 1 := (quarter_unitary N).1
  rw [←ContinuousLinearMap.adjoint_inner_right,←ContinuousLinearMap.star_eq_adjoint,
    ←mul_apply_eq_comp,hu,one_apply_eq_self]

theorem quarter_norm (v : Space N) : ‖quarter N v‖ = ‖v‖ := by
  rw [←sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sq_eq_re_inner (𝕜:=ℂ),
    norm_sq_eq_re_inner (𝕜:=ℂ),quarter_inner]

theorem quarter_mean (h : quarter N * A = B * quarter N) (v : Space N) :
    expval B (quarter N v) = expval A v := by
  rw [expval,←mul_apply_eq_comp,←h,mul_apply_eq_comp,quarter_inner,expval]

theorem quarter_links (q : Fin (r+1) ≃ Fin N) :
    quarter N * links q = links q * quarter N := by
  rw [links,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => (quarter_commute (GraphSpin.singlet_rotational _ _)).symm.eq

theorem quarter_sector (hv : jz N v = (((N:ℝ)/2-ℓ:ℝ):ℂ) • v) :
    number N (quarter N v) = (ℓ:ℂ) • quarter N v := by
  rw [Radius.number_eq,sub_apply,smul_apply,one_apply_eq_self,
    ←mul_apply_eq_comp,quarter_x,mul_apply_eq_comp,hv,map_smul]
  push_cast
  module

theorem charge_path (hw : Regular W) (q : Fin (r+1) ≃ Fin N) {t : ℝ} (ht : 0 < t)
    (hv : jz N v = (((N:ℝ)/2-ℓ:ℝ):ℂ) • v) :
    expval (closeZ W) v ≤ (2/(N:ℝ)+2/t)*ℓ^2*‖v‖^2 + 8*t*ℓ*expval (links q) v := by
  have he := path_sector hw q ht (quarter_sector hv)
  rwa [quarter_mean (quarter_close W),quarter_norm,quarter_mean (quarter_links q)] at he

theorem charge_remove (hw : Regular W) (hv : jz N v = (((N:ℝ)/2-ℓ:ℝ):ℂ) • v) :
    ‖removeZ W v‖^2 ≤ (ℓ-1)*expval (closeZ W) v := by
  have he := remove_sector hw (quarter_sector hv)
  rw [quarter_mean (quarter_close W)] at he
  rw [←quarter_norm (removeZ W v),←mul_apply_eq_comp,quarter_remove,mul_apply_eq_comp,
    neg_apply,norm_neg]
  exact he

theorem charge_create (hw : Regular W) (hv : jz N v = (((N:ℝ)/2-ℓ:ℝ):ℂ) • v) :
    ‖star (removeZ W) v‖^2 ≤ (ℓ-1)*expval (closeZ W) v + 3*ℓ*‖v‖^2 := by
  have he := create_sector hw (quarter_sector hv)
  rw [quarter_mean (quarter_close W),quarter_norm] at he
  rw [←quarter_norm (star (removeZ W) v),←mul_apply_eq_comp,quarter_star (quarter_remove W),
    star_neg (remove W),mul_apply_eq_comp,neg_apply,norm_neg]
  exact he

end Pairs
end Squeezing.WeakAxis
