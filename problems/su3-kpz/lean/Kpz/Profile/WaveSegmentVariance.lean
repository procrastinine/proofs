import Kpz.Profile.WaveSegmentSamples
import Kpz.Profile.WaveSegmentAverage

/-!
# The pointwise variance of a physical matrix rectangle
-/

noncomputable section

open MeasureTheory Filter Matrix Real
open scoped ENNReal Topology Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical

open Square Square.Disk Square.Disk.Table Square.Resampling

open Replacement

/-!
Each independent input is divided into intervals of length r². The trace
changes linearly in r to first order, with a quadratic error controlled by
a common moment bound for all positions of the chosen interval. Tensorizing
the two input variances and sending r to zero leaves only the four terms
from the linear response.
-/

theorem scalar_variance (n : ℕ) [NeZero n] {l L : ℝ}
    (hL : 10^27 ≤ L) (hn : L^9 ≤ n) (hl₀ : 0 ≤ l) (hl₁ : l ≤ L)
    (a b : ℂ) (ha : |a.im| ≤ Square.thickness L) (hb : |b.im| ≤ Square.thickness L)
    (hi : Integrable (Square.lengthOn (Table.loop 1) b) (distributionAt n l))
    (hs : (∫ A, Square.lengthOn (Table.loop 1) b A ∂distributionAt n l) ≤
      10^4 * L * Real.log L) :
    (∫ A, ‖Table.observation 1 (spectral 1 a,spectral 1 b) A -
      Square.angularMean (distributionAt n l) (Table.loop 1) (a,b)‖^2
        ∂distributionAt n l) ≤ Square.scalarVariance L n := by
  refine scalar_variance_of_local n hL hn hl₀ hl₁ a b fun e => ?_
  obtain ⟨M,hM,hm⟩ := joint_window n (by linarith : 1 ≤ L) hl₀ hl₁ e
  obtain ⟨c,hc,hc'⟩ := window_error hM
  refine ⟨5*c,by positivity,?_⟩
  have hl : 0 < L := by linarith
  have hu : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1/(2000*L) :=
    (eventually_lt_nhds (by positivity : (0:ℝ) < 1/(2000*L))).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hu] with r hr hr'
  intro u y hu hy he
  let i : Subdivision L l := ⟨r,u,y,hr,hr'.le,hu,hy,he⟩
  obtain ⟨V,hv,hv'⟩ := remainder_law n e (sq_nonneg i.r) i.left i.right hl₀
  obtain ⟨R,hR,hR',hk⟩ := sample_mean n hL hn hl₀ hl₁ e a b ha hb hi hs i V hv
  have hp := sample_bound hL e ha hb i V hv' hR hR' (hm i)
  have hh := averaged_cost (f:=Replacement.variation e a b i.r) (F:=Replacement.amplitude e a b i.r R V)
    (M:=fun p => 2*(M i p)^23) (S:=Real.log L*Variation.scale L n)
    i.pos.le (hc' i).1 (hc' i).2 (fun o j => (hk o j).1) (fun o j => (hk o j).2) hp
  rw [← sample_energy e a b hl₀ i,← mul_assoc 40] at hh
  exact hh

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical
