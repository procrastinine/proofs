module

public import Squeezing.GraphEnergyThermalCrossing

@[expose] public section

/-!
# A positive energy-density gap at every fixed temperature

No exact matching assumption is needed to force cooling. Even a Gibbs
energy within a subextensive error of the polarized energy requires an
inverse temperature tending to infinity.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Thermal
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture
open scoped InnerProductSpace

open Filter
open scoped Topology

variable {N : ℕ → ℕ} {H : ∀ k, Op (N k)} {c C u : ℝ} {R w : ℕ → ℝ}

structure Family (H : ∀ k, Op (N k)) (c C u : ℝ) (R w : ℕ → ℝ) : Prop where
  growing : Tendsto N atTop atTop
  form : ∀ᶠ k in atTop, Control (H k) c C u (R k) (w k)
  small : Tendsto (fun k => R k / (N k:ℝ)) atTop (𝓝 0)

namespace Family
variable (f : Family H c C u R w)
include f

theorem sizes : Tendsto (fun k => (N k:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp f.growing

theorem log_size :
    Tendsto (fun k => Real.log (N k+1)/(N k:ℝ)) atTop (𝓝 0) := by
  have hN := f.sizes
  have hN' : Tendsto (fun k => (N k:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun k => le_add_of_nonneg_right zero_le_one) hN
  have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hN'
  have hx := hl.mul ((hN.const_div_atTop 1).const_add 1)
  rw [zero_mul] at hx
  apply hx.congr'
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with k hk
  change Real.log (N k+1)/((N k:ℝ)+1)*(1+1/(N k:ℝ)) = _
  field_simp

theorem error (γ : ℝ) :
    Tendsto (fun k => (2*Real.log (N k+1) + γ*(2*R k+u))/(N k:ℝ)) atTop (𝓝 0) := by
  have he := (f.log_size.const_mul 2).add
    (((f.small.const_mul 2).add (f.sizes.const_div_atTop u)).const_mul γ)
  simp only [mul_zero,add_zero] at he
  apply he.congr
  intro k
  ring

theorem hot (β : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k in atTop, ∀ b ≤ β,
      ε*(N k:ℝ) ≤ gibbs (H k) (H k) b - expval (H k) (plusX (N k)) := by
  obtain ⟨_,h⟩ := f.form.exists
  let t := max β 0
  have ht := le_max_right β (0:ℝ)
  have hc := h.positive
  let γ := t+1+4*t*C/c
  have hg : t < γ := by
    have hC := h.bound
    unfold γ t
    exact lt_add_of_lt_of_nonneg (by linarith) (by positivity)
  have hs : 2*(t*C) < γ*c/2 := by
    unfold γ
    rw [add_mul,div_mul_cancel₀ _ hc.ne']
    linarith only [hc,mul_nonneg ht hc.le]
  let d := dilute (2*(t*C)) - dilute (γ*c/2)
  have hd : 0 < d := sub_pos.mpr (dilute_decreasing hs)
  refine ⟨d/2/(γ-t),div_pos (by positivity) (sub_pos.mpr hg),?_⟩
  filter_upwards [f.form,(f.error γ).eventually (gt_mem_nhds (half_pos hd))] with k hk he
  intro b hb
  have hn : (0:ℝ) < N k := by exact_mod_cast hk.size
  have hu := energy_antitone hk.symmetric (hb.trans (le_max_left β 0))
  have hx := hk.separation ht hg.le
  have he' := (div_lt_iff₀ hn).mp he
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hg)
  rw [←mul_assoc,mul_div_cancel₀ _ (sub_pos.mpr hg).ne']
  change _ ≤ (γ-t)*_ at hx
  change gibbs (H k) (H k) t ≤ _ at hu
  change (N k:ℝ)*d-_-_ ≤ _ at hx
  linarith only [he',hx,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hg.le)]

theorem cooling {β : ℕ → ℝ}
    (he : Tendsto (fun k => (gibbs (H k) (H k) (β k) -
      expval (H k) (plusX (N k))) / N k) atTop (𝓝 0)) :
    Tendsto β atTop atTop := by
  apply tendsto_atTop.2
  intro t
  obtain ⟨ε,hε,h⟩ := f.hot t
  filter_upwards [h,he.eventually (gt_mem_nhds hε),f.form] with k hk hu hc
  by_contra! hb
  have hn : (0:ℝ)<N k := by exact_mod_cast hc.size
  exact (not_lt.mpr (hk (β k) hb.le)) ((div_lt_iff₀ hn).mp hu)

theorem crossing (hc : ∀ᶠ k in atTop, Commute (H k) (jz (N k))) :
    ∀ᶠ k in atTop, ∃! β, 0 < β ∧
      gibbs (H k) (H k) β = expval (H k) (plusX (N k)) := by
  obtain ⟨_,h⟩ := f.form.exists
  obtain ⟨ε,hε,hh⟩ := f.hot 0
  have he := (f.small.const_mul 2).add (f.sizes.const_div_atTop (u/4))
  rw [mul_zero,add_zero] at he
  filter_upwards [f.form,hc,hh,he.eventually (gt_mem_nhds (div_pos h.axial
      (by norm_num : (0:ℝ)<4)))] with k hk hq ht hr
  have hn : (0:ℝ) < N k := by exact_mod_cast hk.size
  apply hk.matching hq
  · change 2*(R k/N k)+(u/4)/N k < u/4 at hr
    rw [←mul_div_assoc,←add_div] at hr
    linarith only [(div_lt_iff₀ hn).mp hr]
  exact sub_pos.mp ((mul_pos hε hn).trans_le (ht _ le_rfl))

theorem matched (hc : ∀ᶠ k in atTop, Commute (H k) (jz (N k))) :
    ∃ β : ℕ → ℝ, Tendsto β atTop atTop ∧
      ∀ᶠ k in atTop, 0 < β k ∧
        gibbs (H k) (H k) (β k) = expval (H k) (plusX (N k)) := by
  classical
  have hh (k : ℕ) : ∃ β, (∃ t, 0 < t ∧ gibbs (H k) (H k) t = expval (H k) (plusX (N k))) →
      0 < β ∧ gibbs (H k) (H k) β = expval (H k) (plusX (N k)) := by
    by_cases h : ∃ t, 0 < t ∧ gibbs (H k) (H k) t = expval (H k) (plusX (N k))
    · exact ⟨_,fun _ => h.choose_spec⟩
    exact ⟨0,fun ht => False.elim (h ht)⟩
  choose β hb using hh
  have h := (f.crossing hc).mono fun k hk => hb k hk.exists
  refine ⟨β,f.cooling ?_,h⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with k hk
  rw [hk.2,sub_self,zero_div]

end Family

end Squeezing.GraphEnergy.Thermal
