module

public import Quench.Rapidities.Quantitative
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Approximation of integrable tests by polynomials times the density
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

def weighted (a b : ℝ) (q : Polynomial ℝ) :=
  (Set.Ioc a b).indicator (fun x => q.eval x * density x)

theorem weighted_integrable (a b : ℝ) (q : Polynomial ℝ) : Integrable (weighted a b q) := by
  rw [weighted,integrable_indicator_iff measurableSet_Ioc]
  exact (q.continuous.mul density_continuous).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

theorem weighted_integral (hab : a ≤ b) (q : Polynomial ℝ) (f : ℝ → ℝ) :
    (∫ x, weighted a b q x * f x) = ∫ x in a..b, q.eval x * density x * f x := by
  have he (x : ℝ) : weighted a b q x * f x =
      (Set.Ioc a b).indicator (fun y => q.eval y * density y * f y) x :=
    (Set.indicator_mul_left _ (fun y => q.eval y * density y) f).symm
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioc,intervalIntegral.integral_of_le hab]

theorem weighted_dense {f : ℝ → ℝ} (hf : Integrable f) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℝ, a ≤ b ∧ ∃ q : Polynomial ℝ, (∫ x, ‖f x - weighted a b q x‖) ≤ ε := by
  obtain ⟨g,hg,hd,hg',hg₁⟩ := hf.exists_hasCompactSupport_integral_sub_le (half_pos hε)
  obtain ⟨a,ha⟩ := hg.isCompact.bddBelow
  obtain ⟨b,hb⟩ := hg.isCompact.bddAbove
  let A := a - 1
  let B := max a b
  have hs : Function.support g ⊆ Set.Ioc A B :=
    fun x hx => ⟨(sub_one_lt a).trans_le (ha (subset_tsupport g hx)),
      (hb (subset_tsupport g hx)).trans (le_max_right a b)⟩
  have he := hg'.div density_continuous (fun x => (density_pos x).ne')
  obtain ⟨q,hq⟩ := exists_polynomial_near_of_continuousOn A B
    (fun x => g x / density x) he.continuousOn ε hε
  refine ⟨A,B,(sub_one_lt a).le.trans (le_max_left _ _),q,?_⟩
  have hr (x : ℝ) : ‖g x - weighted A B q x‖ ≤ ε * density x := by
    unfold weighted
    by_cases hx : x ∈ Set.Ioc A B
    · rw [Set.indicator_of_mem hx,norm_eq_abs,abs_sub_comm]
      have hp := density_pos x
      have hu := (hq x (Set.Ioc_subset_Icc_self hx)).le
      rw [← div_le_iff₀ hp,← abs_of_pos hp,← abs_div,abs_of_pos hp,sub_div,mul_div_cancel_right₀ _ hp.ne']
      exact hu
    have hg₀ : g x = 0 := by by_contra h;exact hx (hs h)
    rw [Set.indicator_of_notMem hx,hg₀,sub_zero,norm_zero]
    exact mul_nonneg hε.le (density_pos x).le
  have hi := (hf.sub (weighted_integrable A B q)).norm
  have hj := (hf.sub hg₁).norm
  have ht := (density_integrable.const_mul ε)
  refine (integral_mono hi (hj.add ht) (fun x =>
    (norm_sub_le_norm_sub_add_norm_sub (f x) (g x) (weighted A B q x)).trans
      (add_le_add le_rfl (hr x)))).trans ?_
  simp only [Pi.add_apply,Pi.sub_apply] at hj ⊢
  rw [integral_add hj ht,integral_const_mul,density_mass]
  linarith

end Quench.Bethe
end
