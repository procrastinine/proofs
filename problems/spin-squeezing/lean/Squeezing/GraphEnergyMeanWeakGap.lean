module

public import Squeezing.GraphEnergyMeanBudget
public import Squeezing.GraphEnergyMeanConcentration

@[expose] public section

/-!
# A spectral gap that may tend to zero

The comparison still selects the uniform ordered mode if the pressure
error is smaller than the gap times the volume. A decomposition of
the interaction into a small row sum and a diffuse remainder gives
an explicit sufficient condition.
-/

noncomputable section
namespace Squeezing.GraphEnergy.MeanField
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open Filter Layer.Thermal GraphDynamics
open scoped Topology

variable {n : ℕ → ℕ} {P S : ∀ k, Mat (n k)} {c M : ℕ → ℝ} {u v δ ε : ℝ}

structure WeakGap (P S : ∀ k, Mat (n k)) (c M : ℕ → ℝ) : Prop where
  growing : Tendsto n atTop atTop
  data : ∀ᶠ k in atTop, GapData (P k) (S k) (c k) (M k)
  short : Tendsto (fun k => (M k)^2/c k) atTop (𝓝 0)
  long : Tendsto (fun k => longRatio (P k) (S k) (c k)) atTop (𝓝 0)

namespace WeakGap
variable (g : WeakGap P S c M)
include g

theorem diffuse : Diffuse P 0 := by
  refine Diffuse.of_pointwise g.growing le_rfl (g.data.mono fun k hk => hk.regular) ?_
  have hh := (g.long.const_mul 2).add (g.short.const_mul 2)
  rw [mul_zero,zero_add] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · exact Eventually.of_forall fun k => div_nonneg (frob_nonneg _) (Nat.cast_nonneg _)
  filter_upwards [g.data,g.growing.eventually (eventually_gt_atTop 0)] with k hk hn
  exact hk.frob_ratio hn

theorem volume : Tendsto (fun k => 1/((n k:ℝ)*c k)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds g.long
  · filter_upwards [g.data] with k hk
    exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) hk.positive.le)
  exact g.data.mono fun _ hk => hk.ratio_ge

theorem budget_limit (u : ℝ) (hδ : 0 < δ) :
    Tendsto (fun k => splitError (n k) u (M k) (δ*c k) (frob (P k-S k)) / (n k*c k))
      atTop (𝓝 ((8+3*(4*u)/2)*δ)) := by
  have hh := (((g.short.const_mul (1536*u^2)).add_const ((8+3*(4*u)/2)*δ)).add
    (g.long.const_mul (6*u^2/(16*δ^2)))).add g.volume
  simp only [mul_zero,zero_add,add_zero] at hh
  apply hh.congr'
  filter_upwards [g.data,g.diffuse.sizes.eventually (eventually_gt_atTop 0)] with k hk hn
  have hc := hk.positive
  unfold splitError error longRatio
  field_simp
  ring

theorem budget (hu : 0 ≤ u) (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ᶠ k in atTop,
      splitError (n k) u (M k) (δ*c k) (frob (P k-S k)) ≤ n k*c k*ε := by
  let δ := min 1 (ε/2/(8+3*(4*u)/2))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hh : (8+3*(4*u)/2)*δ ≤ ε/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 8+3*(4*u)/2)).mp (min_le_right _ _)
  refine ⟨δ,hδ,min_le_left _ _,?_⟩
  filter_upwards [g.data,g.diffuse.sizes.eventually (eventually_gt_atTop 0),
    (g.budget_limit u hδ).eventually_lt_const (hh.trans_lt (half_lt_self hε))]
    with k hk hn ht
  rw [mul_comm _ ε]
  exact ((div_lt_iff₀ (mul_pos hn hk.positive)).mp ht).le
theorem tilts {m : ℝ} (hm : Phase u m) (hv : 0 ≤ v) (hu : v < u) (hε : 0 < ε) :
    ∃ t > 0, ∀ᶠ k in atTop, ∀ b : ℝ, |b| = t*c k →
      Capped (coupling (P k) u v + ((b/n k:ℝ):ℂ) • spinError (n k) m)
        (n k*(pressure u m + t*c k*ε)) := by
  obtain ⟨r,hr,hs⟩ := hm.perturb (half_pos hε)
  let t := min r (min u (u-v))
  have ht : 0 < t := lt_min hr (lt_min hm.positive (sub_pos.mpr hu))
  have ht₁ : t ≤ r := min_le_left _ _
  have ht₂ : t ≤ u := (min_le_right _ _).trans (min_le_left _ _)
  have ht₃ : t ≤ u-v := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨δ,hδ,hδ',hb⟩ := g.budget hm.positive.le (show 0 < t*(ε/2) by positivity)
  refine ⟨t,ht,?_⟩
  filter_upwards [g.data,g.growing.eventually (eventually_gt_atTop 0),hb] with k hk hn he
  intro b h
  have hp := hk.positive
  have hh : |b| ≤ t := h.trans_le (mul_le_of_le_one_right ht.le hk.upper)
  have hl := (abs_le.mp hh).1
  have hm' : |max b 0| ≤ u := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((abs_le.mp hh).2.trans ht₂) hm.positive.le
  have h₁ : -u*c k ≤ b := by
    rw [neg_mul]
    exact (neg_le_neg (mul_le_mul_of_nonneg_right ht₂ hp.le)).trans
      ((abs_le.mp h.le).1)
  have h₂ : -v*c k ≤ max b 0 := (neg_product hv hp.le).trans (le_max_right _ _)
  have h₃ : v+max b 0 ≤ u+b := by
    rw [add_max]
    exact max_le (by linarith only [hu]) (by linarith only [hl,ht₃])
  have hx := split_probe hk.regular hk.gap hn hk.short hk.nonneg hv hu.le
    (hh.trans ht₂) hm' h₁ h₂ le_rfl h₃ (hs b (hh.trans ht₁)) (mul_pos hδ hp)
      ((mul_le_of_le_one_right hδ.le hk.upper).trans hδ')
  apply Capped.spin_tilt _ (le_max_left b 0) hn
  intro σ d
  apply (hx σ d).trans
  rw [h]
  linarith only [he]


end WeakGap

end Squeezing.GraphEnergy.MeanField
