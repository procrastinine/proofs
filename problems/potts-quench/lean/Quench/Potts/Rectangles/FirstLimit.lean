module

public import Quench.Potts.Rectangles.FirstWeight

/-!
# Two thermal readings suffice to locate the first level on every large ring
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Matrix

variable {Q : ℕ} [NeZero Q] {n : ℕ} {l : ℝ} {P : Bulk l}
  (D : Calibrated (Fin Q) P) (S : RowSpectrum (Fin Q) n)
  {x₀ x₁ b t K ε : ℝ} {r : ℕ}

namespace Isolated

variable (I : Isolated (Fin Q) P x₀ x₁ b)
  (hh : BoundedHeat (Fin Q) l)
  (hc : ∀ᶠ n : ℕ in atTop, Even n → ∀ S : RowSpectrum (Fin Q) n, S.lowCount P b = r)
include I D hh hc

theorem limit_weight (he : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      |excitedTrace (Fin Q) P x₁ n t - r| < ε := by
  obtain ⟨U,_,hu⟩ := I.resolved D hh hc
  have ht := (Heat.vanish I.separated).const_mul (U * exp b)
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop 1,ht.eventually (gt_mem_nhds he)] with t ht₀ ht'
  filter_upwards [hu t ht₀] with n hn
  exact hn.trans_lt (by rwa [sub_eq_add_neg,exp_add,← mul_assoc,← mul_neg,neg_sub])

theorem first_limit (hQ : 2 ≤ Q) (hr : 0 < r) :
    Tendsto (firstRate (Fin Q) l) atTop (𝓝 x₁) := by
  have h := I.limit_weight D hh hc (show (0:ℝ) < 1/2 by norm_num)
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have ht : Tendsto (fun t : ℝ => exp (t*ε)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const he)
  have hd : Tendsto (fun t : ℝ => 2*t) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  obtain ⟨t,ht₀,ht₁,ht₂,ht₃⟩ := ((eventually_gt_atTop 0).and
    (h.and ((hd.eventually h).and (ht.eventually (eventually_gt_atTop (2*((r:ℝ)+1))))))).exists
  filter_upwards [eventually_gt_atTop 0,ht₁,ht₂] with n hn hu hv
  have hh := (abs_lt.mp hu).2
  have hk := (abs_lt.mp hv).1
  rw [Real.dist_eq,abs_lt]
  constructor
  · have ha := D.leading hQ hn x₁ t
    have he' : exp (t*(x₁-firstRate (Fin Q) l n)) < exp (t*ε) := by linarith
    rw [exp_lt_exp,mul_lt_mul_iff_right₀ ht₀] at he'
    linarith
  by_contra! h'
  have h₁ : exp (t*ε) * excitedTrace (Fin Q) P x₁ n (2*t) ≤
      excitedTrace (Fin Q) P x₁ n t := by
    refine (mul_le_mul_of_nonneg_left (D.doubled n x₁ ht₀.le) (exp_pos _).le).trans ?_
    rw [← mul_assoc,← exp_add]
    exact mul_le_of_le_one_left ((exp_pos _).le.trans (D.leading hQ hn x₁ t))
      (exp_le_one_iff.mpr (by
        rw [← mul_add]
        exact mul_nonpos_of_nonneg_of_nonpos ht₀.le (by linarith)))
  have h₂ := mul_le_mul_of_nonneg_left
    (show 1/2 ≤ excitedTrace (Fin Q) P x₁ n (2*t) by linarith) (exp_pos (t*ε)).le
  linarith

end Isolated

end Quench.Potts
end
