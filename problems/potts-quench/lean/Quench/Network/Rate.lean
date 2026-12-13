module

public import Quench.Network.Odds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# An explicit probability of losing a second independent colour over one unit of time
-/

@[expose] public section
noncomputable section

open Finset

namespace Quench.FK.Network.Slab

open scoped Classical
open Potts Matrix Filter Topology

variable {J E C : Type*} {n L K m r : ℕ} {d : ℝ}

variable (P : Network J E) (C : Type*) [Fintype C]

theorem col_limit (j : J) :
    Tendsto (fun K : ℕ => ((1 + q C * P.jump (1/K) j)⁻¹)^K) atTop
      (𝓝 (Real.exp (-(q C * P.field j)))) := by
  have hi : Tendsto (fun K : ℕ => (K:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hh := (hi.const_add (P.field j)).const_mul (q C)
  rw [add_zero] at hh
  have hx : Tendsto (fun K : ℕ => (K:ℝ) * (q C * P.jump (1/K) j)) atTop
      (𝓝 (q C * P.field j)) := by
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    unfold jump
    field_simp
  simp only [inv_pow,Real.exp_neg]
  exact (Real.tendsto_one_add_pow_exp_of_tendsto hx).inv₀ (Real.exp_pos _).ne'

theorem bond_limit (J : ℝ) :
    Tendsto (fun K : ℕ => ((1 + 1/(K:ℝ) * J)⁻¹)^K) atTop (𝓝 (Real.exp (-J))) := by
  simp only [inv_pow,Real.exp_neg,one_div,inv_mul_eq_div]
  exact (Real.tendsto_one_add_div_pow_exp J).inv₀ (Real.exp_pos _).ne'

variable [Fintype J] [Fintype E]

def reset :=
  (∏ j, Real.exp (-(q C * P.field j))) *
    ∏ e, if 0 < P.exchange e then 1 - Real.exp (-P.exchange e) else 1

theorem reset_pos : 0 < reset P C := by
  refine mul_pos (prod_pos fun j _ => Real.exp_pos _) (prod_pos fun e _ => ?_)
  split
  · rename_i h
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos h))
  exact one_pos

theorem reset_le : reset P C ≤ 1 := by
  have h₀ (e : E) : 0 ≤ if 0 < P.exchange e then 1 - Real.exp (-P.exchange e) else 1 := by
    split
    · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (P.exchange_nonneg e)))
    exact zero_le_one
  refine (mul_le_of_le_one_left (prod_nonneg fun e _ => h₀ e)
    (prod_le_one₀ (fun j _ => (Real.exp_pos _).le) ?_)).trans (prod_le_one₀ (fun e _ => h₀ e) ?_)
  · exact fun j _ => Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg (Nat.cast_nonneg _) (P.field_nonneg j)))
  intro e _
  split
  · exact sub_le_self _ (Real.exp_pos _).le
  exact le_rfl

theorem reset_limit : Tendsto (fun K : ℕ => mass P C (1/K) K) atTop (𝓝 (reset P C)) := by
  refine Tendsto.mul (tendsto_finsetProd _ fun j _ => col_limit P C j)
    (tendsto_finsetProd _ fun e _ => ?_)
  by_cases he : 0 < P.exchange e
  · simpa only [he,ite_true] using (bond_limit (P.exchange e)).const_sub 1
  simp only [he,ite_false]
  exact tendsto_const_nhds

end Quench.FK.Network.Slab
end
