import Kpz.Profile.ScatterMomentMixedForm
import Kpz.Profile.ScatterMomentSelect
import Kpz.Profile.ScatterOpticalRow

/-!
# Testing the optical current with two transfer rows

The relative product of two real rows is a contraction commuting with
the Hamiltonian. Its zeroth and first spectral moments can therefore
be tested together. In the optical limit the cost depends on precisely
the same crossing loss as the gain.
-/

noncomputable section

open Matrix Real MeasureTheory Filter Set Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows
  Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Optical
open Kpz.LaxFamily Scatter Scatter.RectangleModule Cut

variable {n d a s : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d}
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {q : Matrix (Fin d) (Fin d) ℂ}

lemma row_product_dual (R : RectangleModule ι d a s) (hS : IsDefiningSU S)
    (hP : S.h = swapM) (ha₁ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)
    (hh : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) (u k b : ℝ) :
    let W := rowDenom a s u
    let L := rowLoss R hS ha₁ ha q (-u) u
    let ε := (rowLag R hS ha₁ ha q (-u) u 0).re
    1-Dk k^2*L*(2*W-1)/(1+W*(W-1)*Dk k^2) +
      b*(Dk k^2 * (ε + 4*u/W^2*L*rowKernel W k)) ≤
      ∫ ω, Real.sqrt (1+b^2*ω^2) ∂Sk q k := by
  let T := fun v => (R.realGate S hS ha.le ha₁ v).Tf k
  have hn : ‖ContinuousLinearMap.adjoint (T (-u))*T u‖ ≤ 1 := by
    refine (norm_mul_le _ _).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact (mul_le_mul (Gate.norm_Tf_le _ _) (Gate.norm_Tf_le _ _)
      (norm_nonneg (T u)) zero_le_one).trans_eq (one_mul _)
  have h := derivativePair_dual hh h₀ ht ((row_timeInvariant R hS ha₁ ha hP (-u) k).adj.mul
    (row_timeInvariant R hS ha₁ ha hP u k)) hn b
  rw [mul_apply_eq_comp,ContinuousLinearMap.adjoint_inner_right,
    mixed_site_gram R hS ha₁ ha hs hh h₀ ht u k,
    mixed_current_gram R hS ha₁ ha hP hs hh h₀ ht u k] at h
  exact h

private lemma optical_mixed_zero {u W L ε h : ℝ} (hw : 1 ≤ W) (hp : 0 < h)
    {f : ℝ → ℝ} (hf : Continuous f)
    (he : ∀ k : ℝ, 1-Dk k^2*L*(2*W-1)/(1+W*(W-1)*Dk k^2) +
      h⁻¹*(Dk k^2 * (ε + 4*u/W^2*L*rowKernel W k)) ≤ 1+Dk k^2*(h⁻¹*f k)) :
    ε + (4*u/W-h*(2*W-1))*L ≤ f 0 := by
  have hs : Tendsto (fun k : ℝ => Dk k ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    simpa using Dk_tendsto_zero.pow 2
  have hD := (hs.const_mul (W*(W-1))).const_add 1
  rw [mul_zero,add_zero] at hD
  have hK : Tendsto (rowKernel W) (𝓝[≠] 0) (𝓝 W) := by
    simpa only [mul_zero,zero_div,sub_zero,div_one] using!
      (((hs.const_mul (W^2)).div_const 2).const_sub W).div hD one_ne_zero
  have hl := (((hK.const_mul (4*u/W^2*L)).const_add ε).sub
    (tendsto_const_nhds (x := h*L*(2*W-1)) |>.div hD one_ne_zero))
  have hu : ∀ᶠ k in 𝓝[≠] (0:ℝ),
      ε+4*u/W^2*L*rowKernel W k - h*L*(2*W-1)/(1+W*(W-1)*Dk k^2) ≤ f k := by
    filter_upwards [eventually_Dk_pos] with k hk
    apply le_of_mul_le_mul_left _ (show 0 < h⁻¹*Dk k^2 by positivity)
    have hm : h⁻¹ * h = 1 := inv_mul_cancel₀ hp.ne'
    linear_combination he k - Dk k^2*L*(2*W-1)/(1+W*(W-1)*Dk k^2)*hm
  have H := le_of_tendsto_of_tendsto hl (hf.continuousAt.continuousWithinAt) hu
  rw [div_one] at H
  refine le_trans (le_of_eq ?_) H
  have hW := zero_lt_one.trans_le hw
  field_simp
  ring

theorem mixed_zero (R : RectangleModule ι d a s) (hS : IsDefiningSU S)
    (hP : S.h = swapM) (ha₁ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)
    (hh : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) (u : ℝ) {h : ℝ} (hp : 0 < h) :
    let W := rowDenom a s u
    (4*u/W-2*h*W)*rowLoss R hS ha₁ ha q (-u) u ≤
      smoothCurrent (Ik q 0) h + (6+4*d) := by
  intro W
  have hε := rowLag_zero_bound R hS ha₁ ha hP hs hh h₀ ht (-u) u
  have he := optical_mixed_zero (u := u) (L := rowLoss R hS ha₁ ha q (-u) u)
    (ε := (rowLag R hS ha₁ ha q (-u) u 0).re) (rowDenom_ge ha₁ hs u) hp
    (smooth_current_continuous hh h₀ ht hp) (fun k => by
      rw [←smooth_ward hh h₀ ht hp]
      exact row_product_dual R hS hP ha₁ ha hs hh h₀ ht u k _)
  have h' := (abs_le.mp ((Complex.abs_re_le_norm _).trans hε)).1
  have hl := (rowLoss_range R hS ha₁ ha hh h₀ ht (-u) u).1
  unfold W
  linear_combination he + h' + mul_nonneg hp.le hl

theorem mixed_optical (hd : 2 ≤ d) (hh : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0)
    (ha₁ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s) (u : ℝ) {h : ℝ} (hp : 0 < h) :
    let W := rowDenom a s u
    (4*u/W-2*h*W)*lossBound d a s u ≤ smoothCurrent (Ik q 0) h + (6+4*d) := by
  intro W
  obtain ⟨S,hS,hP,_⟩ := permLaxFamilyExists d hd
  let R := exteriorRectangle ha.le s
  obtain ⟨Q,hQ,hQ₀,hQt,hL⟩ := select_charge R hS ha₁ ha hs u
  rw [(Kpz.Main.spectral_charge_independence hd hh h₀ ht hQ hQ₀ hQt 0).2]
  rcases le_total 0 (4*u/W-2*h*W) with h | h
  · exact (mul_le_mul_of_nonneg_left hL h).trans
      (mixed_zero R hS hP ha₁ ha hs hQ hQ₀ hQt u hp)
  · refine (mul_nonpos_of_nonpos_of_nonneg h (lossBound_nonneg hd ha₁ ha hs u)).trans
      (add_nonneg ?_ (by positivity))
    exact integral_nonneg fun ω => by unfold smoothInv; positivity

end Kpz.Profile.Optical
