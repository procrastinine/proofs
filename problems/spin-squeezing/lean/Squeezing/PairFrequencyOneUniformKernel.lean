module

public import Squeezing.PairFrequencyOneControl

@[expose] public section

/-!
# Uniformity on the entire field half-line

At fixed positive mesh coordinate the sampled frequency tends to
the continuum frequency from above. On this frequency range every
controlled kernel is uniformly continuous even when translated by
an arbitrary nonnegative field. This yields a pointwise limit for
the difference between the sampled and continuum integrands.
-/

noncomputable section
namespace Squeezing.PairNoise.Frequency.One.Controlled
open Filter MeasureTheory Set
open scoped Topology

variable {ι : Type*} {p : Filter ι} {m : ℕ} {f : ℝ → ℝ} {v x γ : ℝ}
    {y w : ι → ℝ}

theorem shift_limit (h : Controlled f m) (hv : 0 < v) (hw : Tendsto w p (𝓝 v))
    (hl : ∀ᶠ i in p, v ≤ w i) (hy : ∀ᶠ i in p, 0 ≤ y i) :
    Tendsto (fun i => f (w i+y i)-f (v+y i)) p (𝓝 0) := by
  have ht : Tendsto (fun i => (w i-v+y i,y i)) p (uniformity ℝ) := by
    rw [tendsto_uniformity_iff_dist_tendsto_zero]
    simpa only [Real.dist_eq,add_sub_cancel_right,sub_self,abs_zero] using! (hw.sub_const v).abs
  have hu : Tendsto (fun z : ℝ × ℝ => (f (v+|z.1|),f (v+|z.2|)))
      (uniformity ℝ) (uniformity ℝ) := h.uniform_shift hv
  have hh := tendsto_uniformity_iff_dist_tendsto_zero.mp (hu.comp ht)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply hh.congr'
  filter_upwards [hl,hy] with i hi hi'
  dsimp only [Function.comp_def]
  rw [Real.dist_eq,abs_of_nonneg (add_nonneg (sub_nonneg.mpr hi) hi'),abs_of_nonneg hi',
    show v+(w i-v+y i) = w i+y i by ring]

theorem weighted_limit (h : Controlled f m) (hv : 0 < v) (hw : Tendsto w p (𝓝 v))
    (hl : ∀ᶠ i in p, v ≤ w i) (hy : ∀ᶠ i in p, 0 ≤ y i) :
    Tendsto (fun i => w i*f ((w i)^2+y i)-v*f (v^2+y i)) p (𝓝 0) := by
  have ht := (h.shift_limit (sq_pos_of_pos hv) (hw.pow 2)
    (hl.mono fun _ hi => pow_le_pow_left₀ hv.le hi _) hy).const_mul v
  have hz : Tendsto (fun i => (w i-v)*f ((w i)^2+y i)) p (𝓝 0) := by
    have hb := ((hw.sub_const v).abs.mul_const 10)
    rw [sub_self,abs_zero,zero_mul] at hb
    apply squeeze_zero_norm' _ hb
    filter_upwards [hl,hy] with i hi hi'
    have hp := hv.trans_le hi
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (h.bounded _ (by positivity)) (abs_nonneg _)
  have he := hz.add ht
  rw [mul_zero,add_zero] at he
  apply he.congr
  intro i
  ring

theorem integrand_limit (h : Controlled f m) (hγ : 0 < γ) (hx : 0 < x)
    (hw : Tendsto w p (𝓝 x)) (hl : ∀ᶠ i in p, x ≤ w i) (hy : ∀ᶠ i in p, 0 ≤ y i) :
    Tendsto (fun i => integrand f γ (y i) (w i)-integrand f γ (y i) x) p (𝓝 0) := by
  have hh := (Real.continuous_rpow_const (by positivity : 0 ≤ 1/γ)).tendsto x
  exact h.weighted_limit (Real.rpow_pos_of_pos hx _) (hh.comp hw)
    (hl.mono fun _ hi => Real.rpow_le_rpow hx.le hi (by positivity)) hy

theorem sample_limit {d : ι → ℕ} {b : ι → ℝ} (h : Controlled f m)
    (hγ : 0 < γ) (hx : 0 < x) (hy : ∀ᶠ i in p, 0 ≤ y i) (hp : ∀ᶠ i in p, 0 < b i)
    (hb : Tendsto b p (𝓝 0)) (hw : Tendsto (fun i => (d i:ℝ)*b i) p atTop) :
    Tendsto (fun i => sample (d i) (b i) (integrand f γ (y i)) x -
      integrand f γ (y i) x) p (𝓝 0) := by
  have hl := hp.mono (fun _ hi => (right_bounds hi hx.le).1)
  have ht : Tendsto (fun i => right (b i) ⌊x/b i⌋₊) p (𝓝 x) := by
    have ht' := hb.const_add x
    rw [add_zero] at ht'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht' hl
      (hp.mono fun _ hi => (right_bounds hi hx.le).2)
  apply (h.integrand_limit hγ hx ht hl hy).congr'
  filter_upwards [hp,hw.eventually (eventually_gt_atTop x)] with i hi hi'
  rw [sample_inside _ hi hx.le hi']

end Squeezing.PairNoise.Frequency.One.Controlled
