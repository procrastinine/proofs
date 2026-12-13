module

public import Squeezing.PairFrequencyScale
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# Asymptotic angular noise and squared durations

The law holds for every diverging observation time with $t^\gamma=o(N)$,
which includes every time up to a constant times the square root of
the volume. For γ = 1 the limiting slope of the variance is explicit.
-/

noncomputable section
namespace Squeezing.PairNoise.Frequency

open Filter MeasureTheory Set
open scoped Topology

variable {N t : ℕ → ℝ} {d : ℕ → ℕ} {γ W r g C : ℝ}

def coefficient (γ W r g : ℝ) := r/W^γ * g^2 * area γ

def duration (γ W r : ℝ) := r/W^γ * (2/(2-γ))

theorem coefficient_pos (hγ : 0 < γ) (hu : γ < 2) (hW : 0 < W) (hr : 0 < r)
    (hg : g ≠ 0) : 0 < coefficient γ W r g := by
  have := area_pos hγ hu
  unfold coefficient
  positivity

theorem duration_pos (hu : γ < 2) (hW : 0 < W) (hr : 0 < r) :
    0 < duration γ W r := by
  have := sub_pos.mpr hu
  unfold duration
  positivity

theorem coefficient_eq (hγ : 0 < γ) (W r g : ℝ) :
    coefficient γ W r g = r*g^2*γ/W^γ *
      ∫ u in Ioi (0:ℝ), (1-Real.cos u)*u^(γ-3) := by
  rw [coefficient,area_formula hγ]
  ring

theorem coefficient_one (W r g : ℝ) :
    coefficient 1 W r g = Real.pi*r*g^2/(2*W) := by
  rw [coefficient,area_one,Real.rpow_one]
  ring

theorem duration_one (W r : ℝ) : duration 1 W r = 2*r/W := by
  rw [duration,Real.rpow_one]
  ring

theorem grid_positive (hN : Tendsto N atTop atTop) (ht : Tendsto t atTop atTop)
    (hr : 0 < r) (hd : Tendsto (fun k => 2*(d k:ℝ)/N k) atTop (𝓝 r)) :
    ∀ᶠ k in atTop, 0 < N k ∧ 0 < d k ∧ 0 < t k := by
  filter_upwards [hN.eventually (eventually_gt_atTop 0),ht.eventually (eventually_gt_atTop 0),
    hd.eventually (eventually_gt_nhds hr)] with k hn ht' hk
  refine ⟨hn,Nat.pos_of_ne_zero (fun hz => ?_),ht'⟩
  simp [hz] at hk

theorem mesh_limit (hγ : 0 < γ) (hW : 0 < W) (hr : 0 < r)
    (hN : Tendsto N atTop atTop) (ht : Tendsto t atTop atTop)
    (hd : Tendsto (fun k => 2*(d k:ℝ)/N k) atTop (𝓝 r))
    (hm : Tendsto (fun k => (t k)^γ/N k) atTop (𝓝 0)) :
    Tendsto (fun k => mesh (d k) γ W (t k)) atTop (𝓝 0) ∧
    Tendsto (fun k => (d k:ℝ)*mesh (d k) γ W (t k)) atTop atTop := by
  have hp := grid_positive hN ht hr hd
  constructor
  · have hh := (hm.const_mul (2*W^γ)).div hd hr.ne'
    rw [mul_zero,zero_div] at hh
    apply hh.congr'
    filter_upwards [hp] with k hk
    obtain ⟨hn,hk',ht'⟩ := hk
    rw [Pi.div_apply,mesh,Real.mul_rpow hW.le ht'.le]
    field_simp
  · have hh := (tendsto_rpow_atTop hγ).comp (ht.const_mul_atTop hW)
    apply hh.congr'
    filter_upwards [hp] with k hk
    rw [mesh,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk.2.1.ne')]
    rfl

theorem fine_grid (hγ : 0 < γ) (hu : γ < 2) (hW : 0 < W) (hr : 0 < r) (g : ℝ)
    (hN : Tendsto N atTop atTop) (ht : Tendsto t atTop atTop)
    (hd : Tendsto (fun k => 2*(d k:ℝ)/N k) atTop (𝓝 r))
    (hm : Tendsto (fun k => (t k)^γ/N k) atTop (𝓝 0)) :
    Tendsto (fun k => D (N k) (d k) γ W g (t k) / (t k)^(2-γ))
      atTop (𝓝 (coefficient γ W r g)) ∧
    Tendsto (fun k => R2 (N k) (d k) γ W (t k) / (t k)^(2-γ))
      atTop (𝓝 (duration γ W r)) := by
  have hp := grid_positive hN ht hr hd
  have hpos : ∀ᶠ k in atTop, 0 < mesh (d k) γ W (t k) :=
    hp.mono fun _ hk => mesh_pos hk.2.1 γ hW hk.2.2
  obtain ⟨hs,hw⟩ := mesh_limit hγ hW hr hN ht hd hm
  constructor
  · have hl := sum_limit (shape_envelope hγ hu) hpos hs hw
    apply ((((hd.div_const (W^γ)).mul_const (g^2))).mul hl).congr'
    filter_upwards [hp] with k hk
    exact (D_eq hk.1 hk.2.1 hγ hW g hk.2.2).symm
  have hl := sum_limit (cap_envelope hγ hu) hpos hs hw
  rw [cap_integral hγ hu] at hl
  have h₁ : Tendsto (fun k => 1/(t k)^(2-γ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (sub_pos.mpr hu)).comp ht)
  have h := h₁.add ((hd.div_const (W^γ)).mul hl)
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [hp] with k hk
  exact (R2_eq hk.1 hk.2.1 hγ hW hk.2.2).symm

theorem mesh_small (hu : γ < 2) (hN : Tendsto N atTop atTop) (ht : Tendsto t atTop atTop)
    (hC : ∀ᶠ k in atTop, t k ≤ C * Real.sqrt (N k)) :
    Tendsto (fun k => (t k)^γ/N k) atTop (𝓝 0) := by
  have hh : Tendsto (fun k => C^2/(t k)^(2-γ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (sub_pos.mpr hu)).comp ht)
  have hp := (hN.eventually (eventually_gt_atTop 0)).and (ht.eventually (eventually_gt_atTop 0))
  apply squeeze_zero' _ _ hh
  · filter_upwards [hp] with k hk
    obtain ⟨hn,ht'⟩ := hk
    positivity
  filter_upwards [hp,hC] with k hk hc
  obtain ⟨hn,ht'⟩ := hk
  have hb := pow_le_pow_left₀ ht'.le hc 2
  rw [mul_pow,Real.sq_sqrt hn.le] at hb
  rw [Real.rpow_sub ht',Real.rpow_two]
  field_simp
  simpa only [mul_comm] using hb

theorem law (hγ : 0 < γ) (hu : γ < 2) (hW : 0 < W) (hr : 0 < r) (g : ℝ)
    (hN : Tendsto N atTop atTop) (ht : Tendsto t atTop atTop)
    (hd : Tendsto (fun k => 2*(d k:ℝ)/N k) atTop (𝓝 r))
    (hC : ∀ᶠ k in atTop, t k ≤ C * Real.sqrt (N k)) :
    Tendsto (fun k => D (N k) (d k) γ W g (t k) / (t k)^(2-γ))
      atTop (𝓝 (coefficient γ W r g)) ∧
    Tendsto (fun k => R2 (N k) (d k) γ W (t k) / (t k)^(2-γ))
      atTop (𝓝 (duration γ W r)) :=
  fine_grid hγ hu hW hr g hN ht hd (mesh_small hu hN ht hC)

theorem flat (hW : 0 < W) (hr : 0 < r) (g : ℝ)
    (hN : Tendsto N atTop atTop) (ht : Tendsto t atTop atTop)
    (hd : Tendsto (fun k => 2*(d k:ℝ)/N k) atTop (𝓝 r))
    (hC : ∀ᶠ k in atTop, t k ≤ C * Real.sqrt (N k)) :
    Tendsto (fun k => D (N k) (d k) 1 W g (t k) / t k)
      atTop (𝓝 (Real.pi*r*g^2/(2*W))) ∧
    Tendsto (fun k => R2 (N k) (d k) 1 W (t k) / t k)
      atTop (𝓝 (2*r/W)) := by
  simpa only [show (2:ℝ)-1 = 1 by norm_num,Real.rpow_one,coefficient_one,duration_one]
    using! law zero_lt_one one_lt_two hW hr g hN ht hd hC

end Squeezing.PairNoise.Frequency
