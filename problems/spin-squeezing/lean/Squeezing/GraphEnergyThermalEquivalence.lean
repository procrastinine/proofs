module

public import Squeezing.GraphEnergyThermalGibbs

@[expose] public section

/-!
# Saturating planar order is equivalent to matching the ground energy density

The equivalence holds for arbitrary sequences of spin density matrices.
For Gibbs ensembles the same condition is precisely cooling to zero
temperature, even when the system is far from its ground state in trace norm.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Thermal
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture
open scoped InnerProductSpace

open Mixed Filter Velocity.Pointer
open scoped Topology

variable {n : ℕ → ℕ} {H ρ : ∀ k, Op (n k)} {c C u : ℝ}
  {r w β : ℕ → ℝ}

namespace Family
variable (f : Family H c C u r w)
include f

theorem remainder :
    Tendsto (fun k => (2*r k+u/4)/n k) atTop (𝓝 0) := by
  have h := (f.small.const_mul 2).add (f.sizes.const_div_atTop (u/4))
  rw [mul_zero,add_zero] at h
  exact h.congr fun k => by ring

theorem shortfall_limit (d : ∀ᶠ k in atTop, Density (ρ k))
    (he : Tendsto (fun k => (mean (ρ k) (H k) - expval (H k) (plusX (n k))) / n k)
      atTop (𝓝 0)) :
    Tendsto (fun k => shortfall (ρ k) / n k) atTop (𝓝 0) := by
  have hh := (f.remainder.add he).div_const (min c u)
  rw [add_zero,zero_div] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · filter_upwards [d,f.form] with k hk h
    exact div_nonneg (hk.shortfall_nonneg h.size) (Nat.cast_nonneg _)
  filter_upwards [d,f.form] with k hk h
  rw [le_div_iff₀ (lt_min h.positive h.axial),←add_div,div_mul_eq_mul_div,mul_comm _ (min c u)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact h.static hk (by linarith)

theorem order_limit (d : ∀ᶠ k in atTop, Density (ρ k))
    (he : Tendsto (fun k => (mean (ρ k) (H k) - expval (H k) (plusX (n k))) / n k)
      atTop (𝓝 0)) :
    Tendsto (fun k => mean (ρ k) ((planeError (n k))^2)) atTop (𝓝 0) := by
  have hh := ((f.shortfall_limit d he).add ((f.sizes.const_div_atTop 1).pow 2)).div_const 4
  norm_num at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · filter_upwards [d,f.form] with k hk h
    exact (hk.mean_square h.size).1
  filter_upwards [d,f.form] with k hk h
  have hn : (0:ℝ) < n k := by exact_mod_cast h.size
  apply (hk.mean_square h.size).2.trans_eq
  field_simp

theorem order_iff (d : ∀ᶠ k in atTop, Density (ρ k)) :
    Tendsto (fun k => mean (ρ k) ((planeError (n k))^2)) atTop (𝓝 0) ↔
    Tendsto (fun k => (mean (ρ k) (H k) - expval (H k) (plusX (n k))) / n k)
      atTop (𝓝 0) := by
  refine ⟨fun hm => ?_,f.order_limit d⟩
  have hl := f.remainder.neg
  have hu := ((((f.sizes.const_div_atTop (1/2)).add hm.sqrt).const_mul
    (max C u))).add (f.small.const_mul 2)
  simp only [neg_zero,Real.sqrt_zero,add_zero,mul_zero] at hl hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [d,f.form] with k hk h
    rw [←neg_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith only [h.lower_energy hk,h.polarized]
  filter_upwards [d,f.form] with k hk h
  rw [show 1/(2:ℝ)/n k = 1/(2*n k) by ring]
  apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_left (hk.shortfall_le h.size)
    (h.bound.trans (le_max_left C u))) (2*(r k/n k)))
  rw [←mul_div_assoc,←mul_div_assoc,←add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [h.upper_energy hk,h.polarized_lower]

theorem energy_iff :
    Tendsto (fun k => (gibbs (H k) (H k) (β k) -
      expval (H k) (plusX (n k))) / n k) atTop (𝓝 0) ↔ Tendsto β atTop atTop := by
  refine ⟨f.cooling,fun ht => ?_⟩
  have hl := f.remainder.neg
  rw [neg_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl (ht.const_div_atTop (Real.log 2))
  · filter_upwards [f.form] with k h
    rw [←neg_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith only [h.gibbs_lower (β k),h.polarized]
  filter_upwards [f.form,ht.eventually (eventually_gt_atTop 0)] with k h hb
  have hn : (0:ℝ) < n k := by exact_mod_cast h.size
  rw [div_le_iff₀ hn,div_mul_eq_mul_div,mul_comm (Real.log 2)]
  exact sub_le_iff_le_add'.mpr (energy_entropy _ h.symmetric _ hb _ (plusX_norm _))

theorem saturation :
    Tendsto (fun k => gibbs (H k) ((planeError (n k))^2) (β k)) atTop (𝓝 0) ↔
      Tendsto β atTop atTop := by
  have hd : ∀ᶠ k in atTop, Density (base (H k) (β k)) :=
    f.form.mono fun k h => gibbs_density h.symmetric _
  have hx : (fun k => mean (base (H k) (β k)) ((planeError (n k))^2)) =ᶠ[atTop]
      (fun k => gibbs (H k) ((planeError (n k))^2) (β k)) :=
    f.form.mono fun k h => base_mean h.symmetric _ _
  have he : (fun k => (mean (base (H k) (β k)) (H k) - expval (H k) (plusX (n k)))/n k) =ᶠ[atTop]
      (fun k => (gibbs (H k) (H k) (β k) - expval (H k) (plusX (n k)))/n k) := by
    filter_upwards [f.form] with k h
    rw [base_mean h.symmetric]
  rw [←tendsto_congr' hx,f.order_iff hd,tendsto_congr' he,f.energy_iff]

end Family

theorem Family.entropy_iff (f : Family H c C u r w)
    (hs : ∀ k, (H k).toLinearMap.IsSymmetric) (hb : ∀ᶠ k in atTop, 0 ≤ β k) :
    Tendsto (fun k => (gibbs_density (hs k) (β k)).entropy/n k) atTop (𝓝 0) ↔
      Tendsto β atTop atTop := by
  constructor
  · intro ht
    apply tendsto_atTop.2
    intro t
    let d := dilute (2*(t*C))
    have hd : 0 < d := dilute_positive _
    have hh := ht.add (f.error t)
    rw [add_zero] at hh
    filter_upwards [hb,f.form,hh.eventually (gt_mem_nhds hd)] with k hk h hu
    by_contra! he
    have hn : (1:ℝ) ≤ n k := by exact_mod_cast h.size
    have hn' : (0:ℝ)<n k := by linarith
    have hx := mul_le_mul_of_nonneg_left (dilute_decreasing.antitone
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he.le h.bound)
        (by norm_num : (0:ℝ) ≤ 2))) hn'.le
    have hz := mul_le_mul he.le (show u/n k+2*r k ≤ 2*r k+u by
      linarith only [div_le_self h.axial.le hn])
      (add_nonneg (div_nonneg h.axial.le hn'.le) (mul_nonneg (by norm_num) h.radius))
      (hk.trans he.le)
    rw [←add_div] at hu
    have hu' := (div_lt_iff₀ hn').mp hu
    unfold d at hu'
    linarith only [hu',hx,hz,h.entropy_lower hk,
      Real.log_nonneg (by linarith : (1:ℝ) ≤ n k+1)]
  intro ht
  apply f.entropy_density (fun k => gibbs_density (hs k) (β k)) (f.energy_iff.mpr ht)
  exact Eventually.of_forall fun k => by rw [base_mean (hs k)]; linarith

end Squeezing.GraphEnergy.Thermal
