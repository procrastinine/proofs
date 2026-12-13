module

public import Quench.Three.Fusion.System

/-!
# A uniform estimate on the product of shifted rows

The equation for the squared modulus gives the bound on one edge.
Reflection deals with the opposite edge. At both ends of the strip
boundedness follows from the finite-ring limit of the matrices.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Inversion

variable {n : ℕ} {t : ℂ}

theorem Y_six (n : ℕ) (t : ℂ) : Y n (t+6) = Y n t := by
  have he := weight_six (-(t+6))
  rw [show -(t+6)+6 = -t by ring] at he
  rw [Y, Y, weight_six, ← he]

theorem Y_neg (n : ℕ) (t : ℂ) : Y n (-t) = (Y n t)ᵀ := by
  rw [Y, Y, neg_neg, remainder_transpose]

theorem Z_neg (n : ℕ) (t : ℂ) : Z n (-t) = (Z n t)ᵀ := by
  rw [Z, Z, show -t+3 = -(t+3)+6 by ring, Y_six, Y_neg]

theorem Wpair_neg (hn : 0 < n) (ht : t.im ≠ 0) :
    Wpair n (-t) = (Wpair n t)ᵀ := by
  have h := second_fusion hn (show (-t).im ≠ 0 by simpa using ht)
  rw [show -t-1/2 = -(t+1/2) by ring, show -t+1/2 = -(t-1/2) by ring,
    Z_neg, Z_neg, ← Matrix.transpose_mul, second_fusion hn ht,
    Matrix.transpose_add, Matrix.transpose_one] at h
  exact add_left_cancel h.symm

namespace Level

variable (L : Level n)

theorem w_upper_tail (hn : 0 < n) :
    ∃ M B : ℝ, ∀ t : ℂ, M ≤ t.im → ‖L.w t‖ ≤ B ∧ ‖L.w (-t)‖ ≤ B := by
  let l := Filter.comap Complex.im atTop
  let A : Operator n := 1 + colourShift n 1 + colourShift n 2
  have ht : Tendsto (Wpair n) l (𝓝 A) :=
    large_Wpair hn (f := fun z => z) tendsto_comap
  let g := fun X : Operator n => L.value Xᵀ
  have hg : Continuous g := L.continuous_value.comp continuous_id.matrix_transpose
  have hv := L.continuous_value.continuousAt.tendsto.comp ht
  have hw := hg.continuousAt.tendsto.comp ht
  let B := max ‖L.value A‖ ‖g A‖ + 1
  have ev := hv.norm.eventually_le_const (show ‖L.value A‖ < B by unfold B; grind)
  have ew := hw.norm.eventually_le_const (show ‖g A‖ < B by unfold B; grind)
  have et : ∀ᶠ z : ℂ in l, ‖L.w z‖ ≤ B ∧ ‖L.w (-z)‖ ≤ B := by
    have ep : ∀ᶠ z : ℂ in l, 0 < z.im := tendsto_comap.eventually (eventually_gt_atTop _)
    filter_upwards [ev, ew, ep] with z hz hz' h
    rw [w, w, Wpair_neg hn h.ne']
    exact ⟨hz, hz'⟩
  obtain ⟨M, hM⟩ := eventually_atTop.mp (eventually_comap.mp et)
  exact ⟨M, B, fun t h => hM _ h t rfl⟩

theorem w_bounded (hn : 0 < n) :
    ∃ B : ℝ, ∀ t ∈ strip, ‖L.w t‖ ≤ B := by
  obtain ⟨M, B, hB⟩ := L.w_upper_tail hn
  have hC : IsClosed strip := isClosed_le Complex.continuous_re.abs continuous_const
  have hc := (isCompact_closedBall (0 : ℂ) (M+1)).inter_right hC
  have hd : ContinuousOn L.w strip := by
    intro x hx
    have hh : |x.re| ≤ 1/2 := hx
    exact (L.w_diff (.inl (by linarith))).continuousAt.continuousWithinAt
  obtain ⟨D, hD⟩ := hc.exists_bound_of_continuousOn (hd.mono Set.inter_subset_right)
  refine ⟨max B D, fun t ht => ?_⟩
  by_cases hp : M ≤ t.im
  · exact (hB t hp).1.trans (le_max_left _ _)
  by_cases hm : M ≤ (-t).im
  · simpa only [neg_neg] using (hB (-t) hm).2.trans (le_max_left _ D)
  apply le_trans _ (le_max_right _ _)
  apply hD t
  refine ⟨?_, ht⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hh : |t.re| ≤ 1/2 := ht
  rw [Complex.neg_im] at hm
  have hi : |t.im| ≤ M := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith [Complex.norm_le_abs_re_add_abs_im t]

theorem w_bound (hn : 0 < n) (ht : t ∈ strip) :
    ‖L.w t‖ ≤ 3 := by
  obtain ⟨B, hB⟩ := L.w_bounded hn
  refine strip_max ?_ ⟨B, fun x hx _ => hB x hx⟩ ?_ (fun _ hx => L.w_edge hn hx) ht
  · intro x hx
    have hh : |x.re| ≤ 1/2 := hx
    exact (L.w_diff (.inl (by linarith))).differentiableWithinAt
  intro x hx
  have hh := L.w_edge hn (t := -star x) (by simp [hx])
  simpa only [L.w_reflect, norm_star] using hh

end Level

end Quench.Potts.Three.Spectral
end
