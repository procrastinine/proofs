module

public import Quench.Thermal.EdgeTail

/-!
# The two edge contributions to a spatial harmonic

At either edge the same function is integrated against a translated
cosine. Its transform over the full half-line can replace a truncated
integral with an error independent of momentum.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Real
namespace Quench.Thermal

variable {x u v r t T κ b y : ℝ}


def edgeCos (x κ : ℝ) := ∫ y in Ioi (0:ℝ), edgeExcess x y * cos (κ*y)
def edgeSin (x κ : ℝ) := ∫ y in Ioi (0:ℝ), edgeExcess x y * sin (κ*y)
def edgeShift (x κ u y : ℝ) := edgeExcess x y * cos (κ*(u-y))
def edgeSignal (x κ u : ℝ) := edgeCos x κ * cos (κ*u) + edgeSin x κ * sin (κ*u)

theorem edge_times (hx : 0 < x) (hx' : x < 1) {g : ℝ → ℝ}
    (hg : Measurable g) (hb : ∀ y, |g y| ≤ 1) :
    IntegrableOn (fun y => edgeExcess x y * g y) (Ioi 0) :=
  (edge_integrable hx hx').mul_bdd hg.aestronglyMeasurable (ae_of_all _ hb)

theorem edge_shift_integrable (hx : 0 < x) (hx' : x < 1) (κ u : ℝ) :
    IntegrableOn (edgeShift x κ u) (Ioi 0) :=
  edge_times hx hx' (by fun_prop) (fun _ => abs_cos_le_one _)

theorem edge_signal_eq (hx : 0 < x) (hx' : x < 1) (κ u : ℝ) :
    (∫ y in Ioi (0:ℝ), edgeShift x κ u y) = edgeSignal x κ u := by
  have hc := edge_times hx hx' (g := fun y => cos (κ*y)) (by fun_prop) (fun _ => abs_cos_le_one _)
  have hs := edge_times hx hx' (g := fun y => sin (κ*y)) (by fun_prop) (fun _ => abs_sin_le_one _)
  rw [edgeSignal,edgeCos,edgeSin,← integral_mul_const,← integral_mul_const,
    ← integral_add (hc.mul_const _) (hs.mul_const _)]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
  dsimp only [edgeShift]
  rw [mul_sub,cos_sub]
  ring

theorem edge_shift_tail (hx : 0 < x) (hx' : x < 1) (κ u : ℝ) (ht : 1 ≤ t) :
    |(∫ y in Ioo (0:ℝ) t, edgeShift x κ u y) - edgeSignal x κ u| ≤ 2*exp (-t) := by
  have hh := zero_le_one.trans ht
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hh,
    ← intervalIntegral.integral_Ioi_sub_Ioi (edge_shift_integrable hx hx' κ u) hh,
    edge_signal_eq hx hx',sub_right_comm,sub_self,zero_sub,abs_neg]
  refine le_trans ?_ (edge_tail hx hx' ht)
  refine norm_integral_le_of_norm_le (f := edgeShift x κ u) ((edge_integrable hx hx').mono_set
    (Ioi_subset_Ioi hh)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hp := edge_positive hx (hh.trans_lt hy)
  rw [edgeShift,norm_mul,norm_of_nonneg hp.le]
  exact mul_le_of_le_one_right hp.le (abs_cos_le_one _)

def edgePair (g : ℝ → ℝ) (u r : ℝ) := g (u-r) + g (u+r)

private theorem edge_intervals {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) (hu : 0 < u) :
    IntervalIntegrable (fun r => g (u-r)) volume (-u) u ∧
      IntervalIntegrable (fun r => g (u+r)) volume (-u) u := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : 0 ≤ 2*u)).mpr
    (hg.mono_set fun _ hy => hy.1)
  have h₁ := (hi.comp_sub_left u).symm
  have h₂ := hi.comp_add_left u
  rw [show u-2*u = -u by ring,sub_zero] at h₁
  rw [zero_sub,show 2*u-u = u by ring] at h₂
  exact ⟨h₁,h₂⟩

theorem edge_pair_integrable {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) (hu : 0 < u) :
    IntegrableOn (edgePair g u) (Ioo (-u) u) := by
  obtain ⟨h₁,h₂⟩ := edge_intervals hg hu
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : -u ≤ u)).mp
    (h₁.add h₂)

theorem edge_pair_integral {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) (hu : 0 < u) :
    (∫ r in Ioo (-u) u, edgePair g u r) = 2 * ∫ y in Ioo (0:ℝ) (2*u), g y := by
  obtain ⟨h₁,h₂⟩ := edge_intervals hg hu
  rw [← integral_Ioc_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : -u ≤ u),
    ← intervalIntegral.integral_of_le (by linarith : 0 ≤ 2*u)]
  unfold edgePair
  rw [intervalIntegral.integral_add h₁ h₂,intervalIntegral.integral_comp_sub_left,
    intervalIntegral.integral_comp_add_left]
  simp [two_mul]

end Quench.Thermal
end
