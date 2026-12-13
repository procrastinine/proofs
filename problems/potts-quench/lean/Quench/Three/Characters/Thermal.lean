module

public import Quench.Three.Characters.Stable

/-!
# Inversion symmetry of the limiting trace at independent temperatures

The limiting series has finite thermal weight at every positive aspect
ratio. Rotation of rectangles gives inversion at all sufficiently
small tilts, on an interval independent of the aspect ratio.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Modular

open Spectral Real

variable {ι : Type*} {N : ι → ℕ} {f : Filter ι} {A w : ℝ}

theorem thermal_limit [f.NeBot] (S : ∀ i, RowSpectrum Colour (N i))
    (hn : Tendsto N f atTop)
    (ha : 0 < A) (hw : |sinh (π*w)| ≤ 1/4) :
    Tendsto (fun i => (S i).oblique normalization A w) f (𝓝 (transform count A w)) :=
  ((agrees_count S hn).thermal hn ha hw).2

theorem thermal_summable (ha : 0 < A) (hw : |sinh (π*w)| ≤ 1/4) :
    Summable (fun a : Label => count a * a.weight A w) := by
  let S := fun n => Classical.choice (row_spectrum Colour n)
  have hn : Tendsto (@id ℕ) atTop atTop := tendsto_id
  exact ((agrees_count S hn).thermal hn ha hw).1

theorem count_summable (ha : 0 < A) :
    Summable (fun a : Label => count a * exp (-A * a.rate)) := by
  simpa only [Label.weight,Label.tilt,mul_zero,sinh_zero,cosh_zero,zero_mul,one_mul,add_zero]
    using thermal_summable ha (w := 0) (by norm_num)

theorem thermal_inversion :
    ∃ d : ℝ, 0 < d ∧ ∀ A w : ℝ, 0 < A → |w| < d →
      transform count A w = transform count (1/A) (-w) := by
  obtain ⟨H⟩ := torus
  obtain ⟨d,hd,h⟩ := small_interval H.positive
  refine ⟨d,hd,?_⟩
  intro A w ha hw
  obtain ⟨hw₁,hw₂⟩ := h w hw
  let S := fun n => Classical.choice (row_spectrum Colour n)
  have hn : Tendsto (@id ℕ) atTop atTop := tendsto_id
  obtain ⟨M,hm,hr⟩ := common_aspect hn ha
  let T := fun n => Classical.choice (row_spectrum Colour (M n))
  have hs := thermal_limit S hn ha hw₂
  have ht := thermal_limit T hm (show 0 < 1/A by positivity)
    (show |sinh (π * -w)| ≤ 1/4 by simpa using hw₂)
  exact sub_eq_zero.mp (tendsto_nhds_unique (hs.sub ht)
    (H.exchange_all calibrated S T hn hm ha hr hw₁ hw₂))

end Quench.Potts.Three.Modular
end
