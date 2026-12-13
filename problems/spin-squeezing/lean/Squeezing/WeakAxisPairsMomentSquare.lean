module

public import Squeezing.WeakAxisPairsMomentEntries

@[expose] public section

/-!
# Two choices of weight for the localization bound

The square root of the shifted deficit has a squared difference
bounded by the inverse shifted deficit on each allowed pair of
sectors. This removes the deficit factor from the form bound.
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

theorem linear_step (l k : ℕ) (hl : l ≤ k+2) (hk : k ≤ l+2) :
    ((l:ℝ)+1-(k+1))^2 ≤ 4 := by
  have hl' : (l:ℝ) ≤ k+2 := by exact_mod_cast hl
  have hk' : (k:ℝ) ≤ l+2 := by exact_mod_cast hk
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl') (sub_nonneg.mpr hk')]

theorem root_step (l k : ℕ) (hl : l ≤ k+2) (hk : k ≤ l+2) :
    (Real.sqrt ((l:ℝ)+1)-Real.sqrt ((k:ℝ)+1))^2 ≤ 4*((l:ℝ)+1)⁻¹ := by
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have he : (l:ℝ)+1 ≤ (Real.sqrt ((l:ℝ)+1)+Real.sqrt ((k:ℝ)+1))^2 := by
    calc
      _ = (Real.sqrt ((l:ℝ)+1))^2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_
  rw [←mul_pow,mul_comm,←sq_sub_sq,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  exact linear_step l k hl hk

theorem root_twice (v : Space N) : root N 1 (root N 1 v) = shifted N 1 v := by
  apply GraphDynamics.P_ext
  intro l
  rw [root,shifted,P_weight,P_weight,P_weight,smul_smul,←Complex.ofReal_mul,
    Real.mul_self_sqrt (by positivity)]

theorem root_bound (hs : H.toLinearMap.IsSymmetric) (hb : Band 2 H)
    (hp : ∀ x : Space N, 0 ≤ cost H a x) (v : Space N) :
    |(⟪shifted N 1 v,H v⟫_ℂ).re-expval H (root N 1 v)| ≤
      10*∑ i ∈ range (N+1), ((i:ℝ)+1)⁻¹*cost H a (P N i v) := by
  rw [←root_twice,root,(weight_symm N _).apply_clm]
  exact localization hs hb hp _ _ (fun i => by positivity) root_step v

theorem linear_bound (hs : H.toLinearMap.IsSymmetric) (hb : Band 2 H)
    (hp : ∀ x : Space N, 0 ≤ cost H a x) (v : Space N) :
    |(⟪shifted N 1 v,shifted N 1 (H v)⟫_ℂ).re-expval H (shifted N 1 v)| ≤
      10*∑ i ∈ range (N+1), cost H a (P N i v) := by
  have he := localization hs hb hp (fun i => (i:ℝ)+1) (fun _ => 1)
    (fun _ => zero_le_one) (fun l k hl hk => by simpa using linear_step l k hl hk) v
  simpa only [one_mul,shifted] using he
end Moment

end Pairs
end Squeezing.WeakAxis
