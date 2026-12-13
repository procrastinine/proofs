module

public import Squeezing.WeakAxisPairsMomentCharge

@[expose] public section

/-!
# The mixed moment of charge and spin deficit

Two applications of Cauchy–Schwarz isolate an eighth charge moment,
a first spin loss moment and the norm of the shifted deficit. There
is no need to introduce a charge cutoff for this estimate.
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


namespace Moment
open GraphDynamics
open GraphSpin (P P_hermitian P_commute Band)
variable {H K : Op N} {C : ℝ}

open Radius (Low)
open Shell (below below_norm below_commute)
variable {ι : Type*} [Fintype ι] {B : OrthonormalBasis ι ℂ (Space N)} {E : ι → ℝ}
  {U : Op N}

theorem shifted_positive (v : Space N) : 0 ≤ expval (shifted N 1) v := by
  rw [←root_norm zero_le_one]
  exact sq_nonneg _

theorem spin_charge {T : Op N} (hq : star T = T) (hc : Commute (jz N) T)
    (v : Space N) (k : ℕ) :
    expval T (((jz N)^k) v) = (⟪T v,((jz N)^(k+k)) v⟫_ℂ).re := by
  have hz : star ((jz N)^k) = (jz N)^k := by
    rw [star_pow,show star (jz N) = jz N from
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (GraphCost.axial_symmetric N)]
  rw [expval,move hq,←mul_apply_eq_comp T ((jz N)^k),(hc.pow_left k).symm.eq,
    mul_apply_eq_comp,←move hz,pow_add,mul_apply_eq_comp]

theorem mixed_step (v : Space N) (k : ℕ) :
    expval (shifted N 1) (((jz N)^k) v)^2 ≤
      expval (shifted N 1) v * expval (shifted N 1) (((jz N)^(k+k)) v) := by
  have hs : star (shifted N 1) = shifted N 1 :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (weight_symm _ _)
  have hr : star (root N 1) = root N 1 :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (weight_symm _ _)
  have hc : Commute (jz N) (shifted N 1) := (weight_commute _ (Rotational.total_spin N).z).symm
  have he := spin_charge hs hc v k
  rw [←root_twice,←move hr] at he
  rw [←root_norm zero_le_one v,←root_norm zero_le_one (((jz N)^(k+k)) v),←mul_pow]
  apply pow_le_pow_left₀ (shifted_positive _) _ 2
  rw [he]
  exact re_inner_le _ _

theorem charge_mixed (h₈ : ‖((jz N)^4) v‖^2 ≤ 24*(N:ℝ)^4) :
    (expval (shifted N 1) (jz N v)/N)^2 ≤ 5*expval (shifted N 1) v*‖shifted N 1 v‖ := by
  have h₄ : ‖((jz N)^4) v‖ ≤ 5*(N:ℝ)^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [h₈,show 0 ≤ (N:ℝ)^4 by positivity]
  have hs : star (shifted N 1) = shifted N 1 :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (weight_symm _ _)
  have hc : Commute (jz N) (shifted N 1) := (weight_commute _ (Rotational.total_spin N).z).symm
  have hu : expval (shifted N 1) (((jz N)^2) v) ≤ ‖shifted N 1 v‖*(5*(N:ℝ)^2) := by
    rw [spin_charge hs hc v 2]
    exact (re_inner_le _ _).trans (mul_le_mul_of_nonneg_left h₄ (norm_nonneg _))
  have ht := mixed_step v 1
  rw [pow_one] at ht
  have hd := shifted_positive v
  by_cases hn : N = 0
  · simp only [hn,Nat.cast_zero,div_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity
  rw [div_pow,div_le_iff₀ (by positivity : 0 < (N:ℝ)^2)]
  exact ht.trans ((mul_le_mul_of_nonneg_left hu hd).trans_eq (by ring))

theorem projected_mixed (he : ∀ i, H (B i) = (E i:ℂ) • B i)
    (hz : Commute H (jz N)) (hu : U ∈ unitary (Op N)) (hq : Commute (jz N) U)
    (hv : v = U (below B E h (plusX N))) :
    (expval (shifted N 1) (jz N v)/N)^2 ≤ 5*expval (shifted N 1) v*‖shifted N 1 v‖ := by
  apply charge_mixed
  simpa [Nat.factorial] using projected_charge he hz hu hq hv 4
end Moment

end Pairs
end Squeezing.WeakAxis
