module

public import Quench.Three.Characters.TiltLabels
public import Quench.Potts.Rectangles.ThermalDistinct

/-!
# Recovering all joint multiplicities from one generic oblique direction

Choosing a tilt outside a countable exceptional set makes the transform
injective. Thus comparison in one direction suffices to compare two
candidate spectra.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Modular

open Spectral Real

variable {ι : Type*} {N M : ι → ℕ} {f : Filter ι} {m k : Label → ℕ} {w : ℝ}

theorem transform_injective (hw : |sinh (π*w)| ≤ 1/4)
    (hi : Function.Injective (fun a : Label => a.tilt w))
    (hm : ∀ A : ℝ, 0 < A → Summable (fun a : Label => m a * a.weight A w))
    (hk : ∀ A : ℝ, 0 < A → Summable (fun a : Label => k a * a.weight A w))
    (he : ∀ A : ℝ, 0 < A → transform m A w = transform k A w) : m = k := by
  let u := fun a : Label => (m a:ℝ) - k a
  have h (A : ℝ) (a : Label) :
      exp (-A*a.tilt w) • u a = m a * a.weight A w - k a * a.weight A w := by
    rw [smul_eq_mul,Label.weight]
    unfold u
    ring
  have hs : Summable (fun a => ‖exp (-a.tilt w) • u a‖) := by
    refine ((hm 1 one_pos).sub (hk 1 one_pos)).norm.congr fun a => ?_
    simpa only [neg_one_mul] using congrArg norm (h 1 a).symm
  have hz : ∀ᶠ A : ℝ in atTop, (∑' a, exp (-A*a.tilt w) • u a) = 0 := by
    filter_upwards [eventually_gt_atTop 0] with A hA
    simp_rw [h]
    rw [(hm _ hA).tsum_sub (hk _ hA),sub_eq_zero]
    exact he _ hA
  funext a
  exact_mod_cast (sub_eq_zero.mp (thermal_injective hi (finite_tilt hw) hs hz a))

theorem Agrees.eq_of_oblique [f.NeBot] {S : ∀ i, RowSpectrum Colour (N i)}
    {T : ∀ i, RowSpectrum Colour (M i)} (hs : Agrees f S m) (ht : Agrees f T k)
    (hn : Tendsto N f atTop) (hm : Tendsto M f atTop)
    (hw : |sinh (π*w)| ≤ 1/4) (hi : Function.Injective (fun a : Label => a.tilt w))
    (he : ∀ A : ℝ, 0 < A → Tendsto
      (fun i => (S i).oblique normalization A w - (T i).oblique normalization A w) f (𝓝 0)) :
    m = k := by
  refine transform_injective hw hi (fun _ ha => (hs.thermal hn ha hw).1)
    (fun _ ha => (ht.thermal hm ha hw).1) ?_
  intro A ha
  exact sub_eq_zero.mp (tendsto_nhds_unique
    ((hs.thermal hn ha hw).2.sub (ht.thermal hm ha hw).2) (he _ ha))

end Quench.Potts.Three.Modular
end
