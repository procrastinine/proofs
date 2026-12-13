module

public import Quench.Rapidities.Bare

/-!
# Integration across a finite staircase
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

theorem piecewise_integral {f g : ℝ → ℝ} (s : Finset ℝ) (hf : Continuous f)
    (hab : a ≤ b) (hg : IntervalIntegrable g volume a b)
    (hd : ∀ x ∈ Set.Ioo a b, x ∉ s → HasDerivAt f (g x) x) :
    (∫ x in a..b, g x) = f b - f a := by
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hf.continuousOn
      (fun x hx => hd x hx (by simp)) hg
  | @insert x s _ ih =>
    by_cases he : x ∈ Set.Ioo a b
    · have hl := hg.mono_set (show Set.uIcc a x ⊆ Set.uIcc a b by
        rw [uIcc_of_le hab,uIcc_of_le he.1.le]
        exact Set.Icc_subset_Icc le_rfl he.2.le)
      have hr := hg.mono_set (show Set.uIcc x b ⊆ Set.uIcc a b by
        rw [uIcc_of_le hab,uIcc_of_le he.2.le]
        exact Set.Icc_subset_Icc he.1.le le_rfl)
      rw [← intervalIntegral.integral_add_adjacent_intervals hl hr,
        ih he.1.le hl (fun y hy h' => hd y ⟨hy.1,hy.2.trans he.2⟩ (by simp [hy.2.ne,h'])),
        ih he.2.le hr (fun y hy h' => hd y ⟨he.1.trans hy.1,hy.2⟩ (by simp [hy.1.ne',h']))]
      ring
    · refine ih hab hg fun y hy h' => hd y hy ?_
      have hne : y ≠ x := by rintro rfl;exact he hy
      simp [hne,h']

theorem piecewise_total {f g : ℝ → ℝ} (s : Finset ℝ) (hf : Continuous f)
    (hg : Integrable g) (hd : ∀ x ∉ s, HasDerivAt f (g x) x)
    (ha : Tendsto f atBot (𝓝 a)) (hb : Tendsto f atTop (𝓝 b)) :
    (∫ x, g x) = b - a := by
  refine tendsto_nhds_unique
    (intervalIntegral_tendsto_integral hg tendsto_neg_atTop_atBot tendsto_id)
    ((hb.sub (ha.comp tendsto_neg_atTop_atBot)).congr' ?_)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact (piecewise_integral s hf (neg_le_self ht) hg.intervalIntegrable
    (fun x _ => hd x)).symm

end Quench.Bethe
end
