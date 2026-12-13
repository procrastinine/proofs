module

public import Quench.Three.Fusion.Radial

/-!
# A polynomial weight at the upper end of the spectral strip

Analytic functions of the radial coordinate approach their limits
faster than the square of the height grows. The same weight controls
the logarithms of functions that may have zeros at infinity.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Complex Inversion

def upper : Filter ℂ := comap im atTop

theorem upper_im : Tendsto im upper atTop := tendsto_comap

theorem upper_iff {p : ℂ → Prop} :
    (∀ᶠ z in upper, p z) ↔ ∃ r : ℝ, ∀ z : ℂ, r ≤ z.im → p z := by
  rw [upper,eventually_comap,eventually_atTop]
  exact exists_congr fun r => ⟨fun h z hz => h z.im hz z rfl,
    fun h _ hy z he => h z (he.symm ▸ hy)⟩

theorem upper_local {p : ℂ → Prop} (h : ∀ᶠ z in upper, p z) :
    ∀ᶠ z in upper, ∀ᶠ w in 𝓝 z, p w := by
  obtain ⟨r,hr⟩ := upper_iff.mp h
  filter_upwards [upper_im.eventually (eventually_gt_atTop r)] with z hz
  filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds hz)] with w hw
  exact hr w (le_of_lt hw)

theorem upper_shift {ι : Type*} {l : Filter ι} {s : ι → ℂ}
    (h : Tendsto s l upper) (d : ℂ) : Tendsto (fun i => s i+d) l upper := by
  rw [upper,tendsto_comap_iff]
  exact (upper_im.comp h).atTop_add tendsto_const_nhds

theorem axis_upper : Tendsto (fun y : ℝ => (y:ℂ)*I) atTop upper := by
  simp [upper,tendsto_comap_iff,Function.comp_def]
  exact tendsto_id

instance : upper.NeBot := axis_upper.neBot

theorem upper_radial : Tendsto radial upper (𝓝 0) := radial_limit (f := id) upper_im

def WeightedDecay (f : ℂ → ℂ) := Tendsto (fun z : ℂ => z.im^2 * ‖f z‖) upper (𝓝 0)

theorem radial_decay : WeightedDecay radial := by
  have hp : (0:ℝ) < Real.pi/3 := by positivity
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (upper_im.const_mul_atTop hp)).div_const ((Real.pi/3)^2)
  rw [zero_div] at h
  refine h.congr fun z => ?_
  rw [radial_norm,neg_mul]
  simp only [Function.comp_apply,mul_pow]
  field_simp

variable {f g : ℂ → ℂ} {a : ℂ}

theorem WeightedDecay.congr (h : WeightedDecay f) (he : f =ᶠ[upper] g) : WeightedDecay g := by
  unfold WeightedDecay at *
  exact h.congr' (he.mono fun z hz => by rw [hz])

theorem WeightedDecay.mul (h : WeightedDecay f) (hg : Tendsto g upper (𝓝 a)) :
    WeightedDecay (fun t => f t * g t) := by
  unfold WeightedDecay at *
  simp_rw [norm_mul,← mul_assoc]
  simpa using h.mul hg.norm

theorem WeightedDecay.neg (h : WeightedDecay f) : WeightedDecay (fun t => -f t) := by simpa [WeightedDecay] using h

def QuadraticGrowth (f : ℂ → ℂ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in upper, t ∈ strip → ‖f t‖ ≤ C * t.im^2

namespace QuadraticGrowth

theorem of_limit (h : Tendsto f upper (𝓝 a)) : QuadraticGrowth f := by
  refine ⟨‖a‖+1,by positivity,?_⟩
  filter_upwards [h.norm.eventually (gt_mem_nhds (lt_add_one _)),
    upper_im.eventually (eventually_ge_atTop 1)] with t ht hs _
  exact (le_of_lt ht).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hs))

theorem add (hf : QuadraticGrowth f) (hg : QuadraticGrowth g) : QuadraticGrowth (fun t => f t + g t) := by
  obtain ⟨C,hc,h⟩ := hf
  obtain ⟨D,hd,h'⟩ := hg
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [h,h'] with t ht ht' hs
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (ht hs) (ht' hs))

theorem neg (hf : QuadraticGrowth f) : QuadraticGrowth (fun t => -f t) := by
  simpa [QuadraticGrowth] using hf

theorem sub (hf : QuadraticGrowth f) (hg : QuadraticGrowth g) : QuadraticGrowth (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem const_mul (hf : QuadraticGrowth f) (c : ℂ) : QuadraticGrowth (fun t => c*f t) := by
  obtain ⟨C,hc,h⟩ := hf
  refine ⟨‖c‖*C,by positivity,?_⟩
  filter_upwards [h] with t ht hs
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ht hs) (norm_nonneg _)

theorem identity : QuadraticGrowth id := by
  refine ⟨2,by norm_num,?_⟩
  filter_upwards [upper_im.eventually (eventually_ge_atTop 1)] with t ht hs
  have hx : |t.re| ≤ 1/2 := hs
  have hy : 1 ≤ t.im := ht
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  change |t.re| + |t.im| ≤ 2*t.im^2
  rw [abs_of_nonneg (by linarith : 0 ≤ t.im)]
  nlinarith

theorem times_decay {ι : Type*} {l : Filter ι} {s u : ι → ℂ}
    (hf : QuadraticGrowth f) (hg : WeightedDecay g)
    (hu : Tendsto u l upper) (hs : Tendsto s l upper)
    (he : ∀ᶠ i in l, (s i).im = (u i).im ∧ s i ∈ strip) :
    Tendsto (fun i => f (s i) * g (u i)) l (𝓝 0) := by
  obtain ⟨C,hc,h⟩ := hf
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h₀ := (hg.comp hu).const_mul C
  rw [mul_zero] at h₀
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h₀
  filter_upwards [hs.eventually h,he] with i hi h'
  rw [norm_mul]
  simp only [Function.comp_apply,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((hi h'.2).trans_eq (by rw [h'.1])) (norm_nonneg _)

end QuadraticGrowth

end Quench.Potts.Three.Spectral
end
