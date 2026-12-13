module

public import Squeezing.PairFrequencyOneMonotone

@[expose] public section

/-!
# The three regimes of the asymmetric shift

Below the inverse-frequency integrability threshold the shift grows
as a power. At the threshold the growth is logarithmic and there is
a finite regular part after subtracting the actual density times the
logarithm. Above the threshold the shift converges and a power law
governs its first correction.
-/

noncomputable section
namespace Squeezing.PairNoise.Frequency.One
open Filter MeasureTheory Set
open scoped Topology

variable {d : ℕ → ℕ} {N t : ℕ → ℝ} {γ W r : ℝ}

structure Grid (N t : ℕ → ℝ) (d : ℕ → ℕ) (γ W r : ℝ) : Prop where
  positive : ∀ᶠ n in atTop, 0 < N n ∧ 0 < d n ∧ 0 < t n
  mesh_positive : ∀ᶠ n in atTop, 0 < mesh (d n) γ W (t n)
  fine : Tendsto (fun n => mesh (d n) γ W (t n)) atTop (𝓝 0)
  wide : Tendsto (fun n => (d n:ℝ)*mesh (d n) γ W (t n)) atTop atTop
  density : Tendsto (fun n => (d n:ℝ)/N n) atTop (𝓝 r)

theorem grid (hγ : 0 < γ) (hW : 0 < W) (hr : 0 < r)
    (hN : Tendsto N atTop atTop) (ht : Tendsto t atTop atTop)
    (hd : Tendsto (fun n => (d n:ℝ)/N n) atTop (𝓝 r))
    (hm : Tendsto (fun n => (t n)^γ/N n) atTop (𝓝 0)) : Grid N t d γ W r := by
  have hd' : Tendsto (fun n => 2*(d n:ℝ)/N n) atTop (𝓝 (2*r)) := by
    simpa only [←mul_div_assoc] using hd.const_mul 2
  have hp := grid_positive hN ht (by positivity) hd'
  obtain ⟨hs,hw⟩ := mesh_limit hγ hW (by positivity) hN ht hd' hm
  exact ⟨hp,hp.mono (fun _ h => mesh_pos h.2.1 γ hW h.2.2),hs,hw,hd⟩

theorem Grid.scale_limit (h : Grid N t d γ W r) (g : ℝ) :
    Tendsto (fun n => scale γ W (d n/N n) g) atTop (𝓝 (scale γ W r g)) :=
  (h.density.mul_const (g^2)).div_const _

theorem Grid.sum_limit (h : Grid N t d γ W r) {f E : ℝ → ℝ} (he : Envelope f E) :
    Tendsto (fun n => sum (d n) (mesh (d n) γ W (t n)) f) atTop
      (𝓝 (∫ x in Ioi (0:ℝ), f x)) :=
  Frequency.sum_limit he h.mesh_positive h.fine h.wide

theorem low (hγ : 0 < γ) (hu : γ < 1) (hW : 0 < W) (hr : 0 < r) (g : ℝ)
    (hN : Tendsto N atTop atTop) (ht : Tendsto t atTop atTop)
    (hd : Tendsto (fun n => (d n:ℝ)/N n) atTop (𝓝 r))
    (hm : Tendsto (fun n => (t n)^γ/N n) atTop (𝓝 0)) :
    Tendsto (fun n => mu (N n) (d n) γ W g (t n)/(t n)^(1-γ)) atTop
      (𝓝 (scale γ W r g * γ * lowIntegral γ)) := by
  have h := grid hγ hW hr hN ht hd hm
  have hs := h.sum_limit (velocity_envelope hγ hu)
  rw [low_integral hγ] at hs
  rw [mul_assoc]
  apply ((h.scale_limit g).mul hs).congr'
  filter_upwards [h.positive] with n hn
  exact (mu_scale hn.1 hn.2.1 hγ hW g hn.2.2).symm

theorem Grid.inverse_error (h : Grid N t d γ W r) (hγ : 1 < γ) :
    Tendsto (fun n => primitive γ (d n*mesh (d n) γ W (t n)) -
      sum (d n) (mesh (d n) γ W (t n)) (inverse γ)) atTop (𝓝 0) := by
  have hz := ((primitive_continuous hγ).tendsto _).comp h.fine
  rw [primitive_zero hγ] at hz
  exact squeeze_zero' (h.mesh_positive.mono fun _ hp => (inverse_sum hγ _ hp).1)
    (h.mesh_positive.mono fun _ hp => (inverse_sum hγ _ hp).2) hz

theorem high (hγ : 1 < γ) (hu : γ < 2) (hW : 0 < W) (hr : 0 < r) (g : ℝ)
    (hN : Tendsto N atTop atTop) (ht : Tendsto t atTop atTop)
    (hd : Tendsto (fun n => (d n:ℝ)/N n) atTop (𝓝 r))
    (hm : Tendsto (fun n => (t n)^γ/N n) atTop (𝓝 0)) :
    Tendsto (fun n => (center (N n) (d n) γ W g - mu (N n) (d n) γ W g (t n)) /
      (t n)^(1-γ)) atTop (𝓝 (scale γ W r g * γ * highIntegral γ)) := by
  have hp := zero_lt_one.trans hγ
  have h := grid hp hW hr hN ht hd hm
  have hs := (h.sum_limit (oscillation_envelope hγ hu)).add (h.inverse_error hγ)
  rw [high_integral hp,add_zero] at hs
  rw [mul_assoc]
  apply ((h.scale_limit g).mul hs).congr'
  filter_upwards [h.positive] with n hn
  exact (centered_scale hn.1 hn.2.1 hγ hW g hn.2.2).symm

theorem Grid.log_error (h : Grid N t d 1 W r) :
    Tendsto (fun n => Real.log (1+d n*mesh (d n) 1 W (t n)) -
      sum (d n) (mesh (d n) 1 W (t n)) harmonic) atTop (𝓝 0) := by
  have hz := ((Real.continuousAt_log (by norm_num : (1:ℝ)+0 ≠ 0)).tendsto.comp
    (h.fine.const_add 1))
  rw [add_zero,Real.log_one] at hz
  exact squeeze_zero' (h.mesh_positive.mono fun _ hp => (harmonic_sum _ hp).1)
    (h.mesh_positive.mono fun _ hp => (harmonic_sum _ hp).2) hz

def regular (W : ℝ) := (∫ x in Ioi (0:ℝ), residual x) + Real.log W

theorem flat_regular (hW : 0 < W) (hr : 0 < r) (g : ℝ)
    (hN : Tendsto N atTop atTop) (ht : Tendsto t atTop atTop)
    (hd : Tendsto (fun n => (d n:ℝ)/N n) atTop (𝓝 r))
    (hm : Tendsto (fun n => t n/N n) atTop (𝓝 0)) :
    Tendsto (fun n => mu (N n) (d n) 1 W g (t n) - scale 1 W (d n/N n) g * Real.log (t n))
      atTop (𝓝 (scale 1 W r g * regular W)) := by
  have h := grid zero_lt_one hW hr hN ht hd (by simpa only [Real.rpow_one] using hm)
  have hx := (tendsto_inv_atTop_zero.comp ht).add_const W
  rw [zero_add] at hx
  have hs := ((h.sum_limit residual_envelope).add
    ((Real.continuousAt_log hW.ne').tendsto.comp hx)).sub h.log_error
  rw [sub_zero] at hs
  apply ((h.scale_limit g).mul hs).congr'
  filter_upwards [h.positive] with n hn
  obtain ⟨hn,hp,hv⟩ := hn
  have he : (t n)⁻¹+W = (1+d n*mesh (d n) 1 W (t n))/t n := by
    rw [mesh,Real.rpow_one,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne')]
    field_simp
  have hm' := mesh_pos hp 1 hW hv
  simp only [Function.comp_apply]
  rw [he,Real.log_div (by positivity) hv.ne',flat_scale hn hp hW g hv]
  ring

theorem flat (hW : 0 < W) (hr : 0 < r) (g : ℝ)
    (hN : Tendsto N atTop atTop) (ht : Tendsto t atTop atTop)
    (hd : Tendsto (fun n => (d n:ℝ)/N n) atTop (𝓝 r))
    (hm : Tendsto (fun n => t n/N n) atTop (𝓝 0)) :
    Tendsto (fun n => mu (N n) (d n) 1 W g (t n)/Real.log (t n)) atTop (𝓝 (r*g^2/W)) := by
  have hh := (flat_regular hW hr g hN ht hd hm).div_atTop (Real.tendsto_log_atTop.comp ht)
  have hl := hh.add ((hd.mul_const (g^2)).div_const W)
  rw [zero_add] at hl
  apply hl.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 1)] with n hn
  have hp := Real.log_pos hn
  simp only [Function.comp_apply,scale,Real.rpow_one]
  field_simp
  ring

end Squeezing.PairNoise.Frequency.One
