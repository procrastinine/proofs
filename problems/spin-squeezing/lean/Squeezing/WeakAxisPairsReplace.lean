module

public import Squeezing.WeakAxisPairsPath

@[expose] public section

/-!
# Replacing one endpoint of an axial bond

To compare two bonds through a common site, interchange their other
endpoints. The form error is bounded by the exchange cost on the two
original bonds.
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


open Radius (separation separation_norm separation_nn)
variable {s : ℝ}

def correlation (v : Space N) (i j : Fin N) := expval (site Z i * site Z j) v

theorem corr_cross (i j : Fin N) (v w : Space N) :
    |(⟪v,(site Z i * site Z j) w⟫_ℂ).re| ≤ 1/4*‖v‖*‖w‖ := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  have he : ‖site Z i * site Z j‖ ≤ 1/4 := by
    refine (norm_mul_le _ _).trans ?_
    exact (mul_le_mul (z_axis.site_norm i) (z_axis.site_norm j)
      (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  refine (mul_le_mul_of_nonneg_left ((site Z i * site Z j).le_opNorm _)
    (norm_nonneg v)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ ‖v‖*‖w‖ by positivity)]

theorem corr_cap (v : Space N) (i j : Fin N) : |correlation v i j| ≤ ‖v‖^2/4 :=
  (corr_cross i j v v).trans_eq (by ring)

theorem corr_change (i j : Fin N) (v w : Space N) :
    |correlation v i j - correlation w i j| ≤ 1/4*(‖v‖+‖w‖)*‖v-w‖ := by
  have he : correlation v i j - correlation w i j =
      (⟪v-w,(site Z i * site Z j) v⟫_ℂ).re +
      (⟪w,(site Z i * site Z j) (v-w)⟫_ℂ).re := by
    rw [inner_sub_left,map_sub,inner_sub_right,Complex.sub_re,Complex.sub_re]
    unfold correlation expval
    ring
  rw [he]
  exact (abs_add_le _ _).trans
    ((add_le_add (corr_cross i j (v-w) v) (corr_cross i j w (v-w))).trans_eq (by ring))

theorem corr_relabel (p : Equiv.Perm (Fin N)) (i j : Fin N) (v : Space N) :
    correlation (permute p v) (p i) (p j) = correlation v i j := by
  simp only [correlation,expval,mul_apply_eq_comp,←Radius.Cells.site_relabel,
    LinearIsometryEquiv.inner_map_map]

theorem corr_compare (v : Space N) (hi : i ≠ j) (hk : i ≠ k) :
    |correlation v i j - correlation v i k| ≤
      ‖v‖*(2*separation v i j+separation v i k) := by
  let p := Equiv.swap j k
  have hp := corr_relabel p i j v
  rw [show p i = i from Equiv.swap_apply_of_ne_of_ne hi hk,
    show p j = k from Equiv.swap_apply_left j k] at hp
  rw [←hp,abs_sub_comm]
  refine (corr_change _ _ v (permute p v)).trans ?_
  have h := Radius.separation_path v j i k
  rw [Radius.separation_symm v j i,separation_norm v j k] at h
  rw [LinearIsometryEquiv.norm_map]
  unfold p
  linarith only [mul_le_mul_of_nonneg_left h (norm_nonneg v)]

theorem corr_bound (v : Space N) (hi : i ≠ j) (hk : i ≠ k) (hs : 0 < s) :
    |correlation v i j - correlation v i k| ≤
      s*separation v i j^2 + s*separation v i k^2 + 5/(4*s)*‖v‖^2 := by
  refine (corr_compare v hi hk).trans ?_
  apply (mul_le_mul_iff_right₀ hs).mp
  have hh : s*(5/(4*s)*‖v‖^2) = 5/4*‖v‖^2 := by field_simp
  rw [mul_add s _ (5/(4*s)*‖v‖^2),hh]
  linarith only [sq_nonneg (s*separation v i j-‖v‖),
    sq_nonneg (s*separation v i k-‖v‖/2)]

end Pairs
end Squeezing.WeakAxis
