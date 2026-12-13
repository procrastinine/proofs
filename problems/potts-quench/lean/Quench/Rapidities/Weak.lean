module

public import Quench.Rapidities.WeightedTests

/-!
# The weak limits of both powers of the centred staircase
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

/-- The length diverges and the twist may vary. No regularity is needed
of the dependence of the roots on the twist or on the length. -/
structure Fills {ι : Type*} (ξ K R : ℝ → ℝ) (l : Filter ι)
    (N : ι → ℕ) (U : (i : ι) → Fin (N i) → ℝ) (Z : ι → ℝ → ℝ) (C : ι → ℝ) : Prop where
  length : Tendsto N l atTop
  roots : ∀ᶠ i in l, Filled ξ K R (U i) (Z i) (C i)
  twists : ∀ᶠ i in l, |C i| ≤ 1/2

namespace Fills

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {U : (i : ι) → Fin (N i) → ℝ}
  {Z : ι → ℝ → ℝ} {C : ι → ℝ}
variable (h : Fills ξ K R l N U Z C) (g : CriticalKernel ξ K R m)

variable {P p f : ℝ → ℝ}

include h g

theorem weighted_weak (hp : Centred P p) (hab : a ≤ b) (q : Polynomial ℝ) :
    Tendsto (fun i => ∫ x, weighted a b q x * p (deviation (U i) (Z i) (C i) x)) l (𝓝 0) := by
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    q.continuous.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    q.derivative.continuous.continuousOn
  have ht : Tendsto (fun i => 2*(N i:ℝ)) l atTop :=
    (tendsto_natCast_atTop_atTop.comp h.length).const_mul_atTop (by norm_num)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    (ht.const_div_atTop (A+A + B*|b-a| + A*(∫ s, ‖deriv R s‖)*|b-a|))
  filter_upwards [h.roots,h.twists,ht.eventually (eventually_gt_atTop 0)] with i hi hc hn
  rw [sub_zero,weighted_integral hab,le_div_iff₀ hn,mul_comm]
  exact hp.quantitative g hi hc hab q.hasDerivAt q.derivative.continuous hA hB

/-- Every centred test of the staircase converges weakly to zero, including
the linear test and the quadratic test after subtraction of its mean. -/
theorem weak (hp : Centred P p) (hf : Integrable f) :
    Tendsto (fun i => ∫ x, f x * p (deviation (U i) (Z i) (C i) x)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨a,b,hab,q,hq⟩ := weighted_dense hf (half_pos hε)
  have ht := Metric.tendsto_nhds.mp (h.weighted_weak g hp hab q) (ε/2) (half_pos hε)
  filter_upwards [h.roots,ht] with i hi ht
  refine lt_of_le_of_lt (dist_triangle _ (∫ x, weighted a b q x * p
    (deviation (U i) (Z i) (C i) x)) _) ((add_lt_add_of_le_of_lt ?_ ht).trans_eq (add_halves ε))
  rw [dist_eq_norm,← integral_sub (hp.integral hi hf)
    (hp.integral hi (weighted_integrable a b q))]
  have hu := ((hp.integral hi hf).sub (hp.integral hi (weighted_integrable a b q))).norm
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hu
    (hf.sub (weighted_integrable a b q)).norm ?_).trans hq)
  intro x
  simp only [Pi.sub_apply,← sub_mul]
  exact norm_product_one le_rfl (hp.norm hi _)

theorem first (hf : Integrable f) :
    Tendsto (fun i => ∫ x, f x * deviation (U i) (Z i) (C i) x) l (𝓝 0) :=
  h.weak g centred_first hf

theorem second (hf : Integrable f) :
    Tendsto (fun i => ∫ x, f x * deviation (U i) (Z i) (C i) x ^ 2) l (𝓝 ((∫ x, f x)/12)) := by
  have ht := h.weak g centred_second hf
  have h₀ : (∫ x, f x)/12 = 0 + (∫ x, f x * (1/12)) := by rw [integral_mul_const];ring
  rw [h₀]
  refine (ht.add tendsto_const_nhds).congr' ?_
  filter_upwards [h.roots] with i hi
  rw [← integral_add (centred_second.integral hi hf) (hf.mul_const _)]
  exact integral_congr_ae (.of_forall fun x => by ring)

theorem shifted (hc : Tendsto C l (𝓝 c)) (hf : Integrable f) :
    Tendsto (fun i => ∫ x, f x * discrepancy (U i) (Z i) x) l (𝓝 ((∫ x, f x)*c)) := by
  have ht := h.first g hf
  rw [← zero_add ((∫ x, f x)*c)]
  refine (ht.add (hc.const_mul _)).congr' ?_
  filter_upwards [h.roots] with i hi
  rw [← integral_mul_const,← integral_add (centred_first.integral hi hf) (hf.mul_const _)]
  exact integral_congr_ae (.of_forall fun x => by unfold deviation;ring)

end Fills

end Quench.Bethe
end
