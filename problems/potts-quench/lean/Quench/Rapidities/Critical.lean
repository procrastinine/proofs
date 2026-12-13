module

public import Quench.Rapidities.Uniform

/-!
# Cylinder energy and gap from arbitrary twists
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

namespace Branch

variable {δ h : ℝ} {α : ℕ → ℝ → ℝ} (hb : Branch ξ K R h α) (g : CriticalKernel ξ K R m)

include hb g

theorem moving (δ : ℝ) {C : ℕ → ℝ} (hc : Tendsto C atTop (𝓝 c))
    (ht : ∀ᶠ n in atTop, |C n| ≤ 1/2) :
    Tendsto (fun n => shift ξ δ h α n (C n)) atTop (𝓝 (2*velocity δ h*twistTerm m c)) := by
  have he : Tendsto (fun n => shift ξ δ h α n (C n) - 2*velocity δ h*twistTerm m (C n))
      atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hb.twist g δ (half_pos hε),ht] with n hn ht'
    rw [Real.dist_eq,sub_zero]
    exact (hn _ ht').trans_lt (half_lt_self hε)
  have hf : Continuous (fun s => 2*velocity δ h*twistTerm m s) := by unfold twistTerm;fun_prop
  simpa only [Function.comp_apply,zero_add,sub_add_cancel] using
    he.add (hf.continuousAt.tendsto.comp hc)

theorem fixed (δ : ℝ) (hc : |c| ≤ 1/2) :
    Tendsto (fun n => shift ξ δ h α n c) atTop (𝓝 (2*velocity δ h*twistTerm m c)) :=
  hb.moving g δ tendsto_const_nhds (.of_forall fun _ => hc)

/-- At a fixed twist the same coefficient determines the energy per site.
The proof allows the twist to drift arbitrarily inside the allowed window. -/
theorem bulk_limit (δ : ℝ) {C : ℕ → ℝ}
    (ht : ∀ᶠ n in atTop, |C n| ≤ 1/2) :
    Tendsto (fun n : ℕ => (2*(n:ℝ) - δ*α n (C n))/n) atTop (𝓝 (bulk ξ δ h)) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hb' : ∃ A, ∀ c : ℝ, |c| ≤ 1/2 → ‖2*velocity δ h*twistTerm m c‖ ≤ A := by
    have hf : Continuous (fun s => 2*velocity δ h*twistTerm m s) := by unfold twistTerm;fun_prop
    obtain ⟨A,hA⟩ := (isCompact_Icc (a := -(1/2:ℝ)) (b := 1/2)).exists_bound_of_continuousOn
      hf.continuousOn
    exact ⟨A,fun c hc => hA c (abs_le.mp hc)⟩
  obtain ⟨A,hA⟩ := hb'
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (hn.const_div_atTop (1+A))
  filter_upwards [hb.twist g δ one_pos,ht,eventually_gt_atTop 0] with n h₁ h₂ hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : (2*(n:ℝ) - δ*α n (C n))/n - bulk ξ δ h = -shift ξ δ h α n (C n) / n^2 := by
    unfold shift
    field_simp
    ring
  rw [he,norm_div,norm_neg,norm_of_nonneg (sq_nonneg _)]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  let t := 2*velocity δ h*twistTerm m (C n)
  refine (norm_le_norm_sub_add (shift ξ δ h α n (C n)) t).trans (add_le_add ?_ (hA _ h₂))
  rw [norm_eq_abs]
  exact h₁ _ h₂

theorem gap (δ : ℝ) (ha : |a| ≤ 1/2) (hb' : |b| ≤ 1/2) :
    Tendsto (fun n : ℕ => n * (δ*(α n a - α n b))) atTop
      (𝓝 (2*velocity δ h*(twistTerm m a - twistTerm m b))) := by
  rw [mul_sub]
  refine ((hb.fixed g δ ha).sub (hb.fixed g δ hb')).congr fun n => ?_
  unfold shift; ring

/-- The two standard dimensionless finite-size measurements at a critical
cluster weight. The singular endpoint in the second limit uses no endpoint roots. -/
theorem critical {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ < π/2)
    (hm : m = (π-2*γ)/(2*(π-γ))) (hv : velocity δ h ≠ 0) :
    Tendsto (fun n : ℕ => 6 * shift ξ δ h α n (γ/π) / (π*velocity δ h)) atTop
        (𝓝 (1-6*γ^2/(π*(π-γ)))) ∧
    Tendsto (fun n : ℕ => n * (δ*(α n (γ/π) - α n (1/2))) / (2*π*velocity δ h)) atTop
        (𝓝 ((π^2/4-γ^2)/(2*π*(π-γ)))) := by
  have ht : |γ/π| ≤ 1/2 := by
    rw [abs_of_nonneg (by positivity),div_le_iff₀ pi_pos];linarith
  have hp : π-γ ≠ 0 := by linarith [pi_pos]
  constructor
  · convert ((hb.fixed g δ ht).const_mul 6).div_const (π*velocity δ h) using 2
    unfold twistTerm
    rw [hm]
    field_simp
    ring
  · convert (hb.gap g δ ht (show |(1/2:ℝ)| ≤ 1/2 by norm_num)).div_const
      (2*π*velocity δ h) using 2
    unfold twistTerm
    rw [hm]
    field_simp
    ring

end Branch

end Quench.Bethe
end
