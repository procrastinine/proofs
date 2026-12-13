import Kpz.Profile.ScatterFrequencyTests
import Kpz.Profile.ScatterFrequencyMoment

/-!
# A concrete signed distribution for the compact approximation

The finite frequency law has the exact bounded test formula and the
fifth-power cutoff estimate. Both hold for every nonnegative rapidity
window once the width scale is at least four.
-/

noncomputable section

open Set MeasureTheory

namespace Kpz.Profile.Scatter.Cell.Frequency

variable {C : Cutoff} {d : ℕ} [NeZero (d - 1)] {M N B U A α : ℝ}

theorem intensity (hb : UniformBounds C d B) (hm : 4 ≤ M) (hn : 0 ≤ N)
    (hu : 0 ≤ U) (ha : 12 * d * B ≤ A) :
    let ρ := (rate_density hb hm N U).law
    CutoffIntensity ρ.mass (ρ.normalize : Measure (Mark d)) (fun p => clip U p.1.2) A M U N := by
  dsimp only
  intro f hf hp
  obtain ⟨L,hl⟩ := test_bounds f hf M hu
  have h := tests hb hm N U
  dsimp only at h
  have h₁ := (h (shiftTest d M U f) (measurable_shiftTest d M U hf) ⟨L, fun _ => hl⟩).2.tsum_eq
  simp only [shiftTest, clip_eq (abs_le.mp (clip_bound hu _))] at h₁
  exact h₁.ge.trans (sum_bound hb hm hn hu ha hf hp)

def distribution (hb : UniformBounds C d B) (hm : 4 ≤ N ^ (1 - α)) (hn : 0 ≤ N)
    (ha : 12 * d * B ≤ A) : SignedDistribution (Mark d) d α A N where
  r := (rate_density hb hm N (N ^ (1 - α/3))).law.mass
  ν := (rate_density hb hm N (N ^ (1 - α/3))).law.normalize
  i p := index C (N ^ (1 - α)) N p.1
  v p := clip (N ^ (1 - α/3)) p.1.2
  index := (index_measurable C d _ N).comp measurable_fst
  rapidity := (clip_measurable _).comp (measurable_snd.comp measurable_fst)
  widths p := position_width hm p.1.1
  cutoff _ := clip_bound (Real.rpow_nonneg hn _) _
  intensity := intensity hb hm hn (Real.rpow_nonneg hn _) ha

theorem samples (hb : UniformBounds C d B) (hm : 4 ≤ N ^ (1 - α)) (hn : 0 ≤ N)
    (ha : 12 * d * B ≤ A) :
    SamplesFrequency (distribution hb hm hn ha) C :=
  tests hb hm N (N ^ (1 - α/3))

end Kpz.Profile.Scatter.Cell.Frequency
