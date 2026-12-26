import Kpz.Ballistic.GibbsDeficit

/-!
# Polynomial dimensions and the size of the Gibbs deficit

We measure the deficit per unit of auxiliary width. It tends to zero
for every sequence of at most polynomial dimension.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

namespace Gaps

variable {n : ℕ → ℕ} [∀ s, NeZero (n s)]

lemma sublinear (h : ∃ k : ℕ, ∀ᶠ s in atTop, n s ≤ (s+1)^k) :
    Tendsto (fun s => error (n s) / (s:ℝ)) atTop (𝓝 0) := by
  obtain ⟨k,hk⟩ := h
  have ht : Tendsto (fun s : ℕ => Real.log s ^ 2 / (s:ℝ)) atTop (𝓝 0) :=
    (Real.isLittleO_pow_log_id_atTop (n:=2)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun s : ℕ => 9 / (s:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu := (ht.const_mul ((4*(k:ℝ))^2)).add hz
  rw [mul_zero,zero_add] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (.of_forall fun s => div_nonneg (error_pos _).le (by positivity)) ?_
  filter_upwards [hk,eventually_ge_atTop 2] with s hs hs'
  have hn : 1 ≤ (n s:ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ n s)
  have hq : (n s:ℝ) ≤ ((s:ℝ)^2)^k := by
    exact_mod_cast hs.trans (Nat.pow_le_pow_left (by nlinarith) k)
  have hl := Real.log_le_log (by linarith : 0 < (n s:ℝ)) hq
  rw [Real.log_pow,Real.log_pow] at hl
  have hd : 2 * Real.log (n s) ≤ 4 * k * Real.log s := by push_cast at hl; linarith
  rw [error,add_div,← mul_div_assoc,← mul_pow]
  exact add_le_add_left (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg (by norm_num) (Real.log_nonneg hn)) hd 2) (by positivity)) _

end Gaps

end Kpz.Ballistic
