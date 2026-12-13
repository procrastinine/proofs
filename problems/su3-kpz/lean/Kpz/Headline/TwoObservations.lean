import Kpz.Headline.MomentPositive
import Kpz.Headline.Distinct
import Kpz.Profile.WaveReferenceBand
import Kpz.Profile.WaveMomentumBand
import Kpz.Profile.WaveMomentumDominated

/-!
# Comparing the spin response by measuring two first moments

The first result applies at any dimension and time. The two observations
are made at zero and at 7/5 times the central reference height. The
second result passes to large times on the basis of just those two
scalar limits. It also excludes almost-everywhere convergence to a
fixed dilation of the proposed density.
-/

noncomputable section

open Set Real Matrix MeasureTheory Filter
open scoped Topology

namespace Kpz.Headline

open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate

variable {d : ℕ} {q : Matrix (Fin d) (Fin d) ℂ} {c : ℝ → ℤ → ℝ}
  {C w : ℝ → ℝ} {N : ℝ}

/-- The information used about the two reference curves. -/
structure ReferenceHeights (C w : ℝ → ℝ) : Prop where
  lower : 1.24477 ≤ C 0
  upper : C 0 ≤ 1.245
  inner : normalized C ≤ 0.157275766
  shape : Shape w
  nonneg : ∀ y, 0 ≤ w y
  centre : 0 < potential w 1 0
  ratio : 0.159887609 ≤ normalized (potential w 1)
  outer : (potential w 1 (4*potential w 1 0) - 4*potential w 1 0) / potential w 1 0 ≤ 0.000144

/-- Even at one fixed time, the observations distinguish all trial widths. -/
theorem Thermodynamic.two_heights (h : Thermodynamic q c) (hd : 2 ≤ d)
    (hh : qᴴ = q) (hn : q ≠ 0) (ht : trace q = 0)
    (hr : ReferenceHeights C w) (he : TwoHeights (height c N) C) :
    BandGap (rescaled c N) w (101/10^9) := by
  have hp := h.height_positive hd hh hn ht N 2001 Grid.point
  intro a ha
  by_contra! hbad
  apply reject_increments hr.lower hr.upper hr.inner hr.shape hr.nonneg hr.centre
    hr.ratio hr.outer he hp ha
  intro x
  rw [height_zero,height,add_sub_cancel_left]
  exact Clock.band_increment (measurable_rescaled c N) (h.abs_rescaled_le_one hd hh hn ht N)
    hr.shape hr.nonneg (integrable_of_height hr.centre)
    (by norm_num : (0:ℝ) < 1/10^12) (by norm_num : (0:ℝ) < 10^5)
    (by norm_num : (0:ℝ) ≤ 101/10^9) (symmetric_band (rescaled_even c N) hbad) x

/-- A thermodynamic trace for which the two rescaled heights have
limits within the indicated error of C. -/
def Observations (c : ℝ → ℤ → ℝ) (C : ℝ → ℝ) : Prop :=
  ∃ A B : ℝ, |A - C 0| < 0.00156 ∧ |B - C (7*C 0/5)| < 0.00156 ∧
    Tendsto (fun N => height c N 0) atTop (𝓝 A) ∧
    Tendsto (fun N => height c N (7*C 0/5)) atTop (𝓝 B)

theorem two_observations (hd : 2 ≤ d)
    (hh : qᴴ = q) (hn : q ≠ 0) (ht : trace q = 0)
    (hr : ReferenceHeights C w) (hobs : ∀ c, Thermodynamic q c → Observations c C) :
    Excludes q w := by
  have : NeZero d := ⟨by omega⟩
  refine ⟨⟨_,thermodynamic_ct hh⟩,?_⟩
  intro c hc
  obtain ⟨A,B,h₁,h₂,ha,hb⟩ := hobs c hc
  constructor
  · filter_upwards [(ha.sub_const _).abs.eventually (gt_mem_nhds h₁),
      (hb.sub_const _).abs.eventually (gt_mem_nhds h₂)] with N hNa hNb
    exact hc.two_heights hd hh hn ht hr ⟨hNa.le,hNb.le⟩
  intro a ha' hfit
  let V := fun x => A + (potential w a x - potential w a 0)
  have hv : ∀ x, Tendsto (fun N => height c N x) atTop (𝓝 (V x)) := by
    have hA' : Tendsto (firstHeight c) atTop (𝓝 A) := by simpa only [height_zero] using ha
    intro x
    have hl := Clock.cosineIncrement_tendsto (.of_forall (measurable_rescaled c))
      (.of_forall (hc.abs_rescaled_le_one hd hh hn ht)) hfit x
    rw [Clock.cosine_potential hr.shape hr.nonneg (integrable_of_height hr.centre)] at hl
    exact hA'.add hl
  have hsum (n : ℕ) (t : Fin n → ℝ) : 0 ≤ ∑ i, ∑ j, (V (t i-t j) - |t i-t j|) := by
    have hconv : Tendsto (fun N => ∑ i, ∑ j, (height c N (t i-t j) - |t i-t j|)) atTop
        (𝓝 (∑ i, ∑ j, (V (t i-t j) - |t i-t j|))) := by
      refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
      exact (hv (t i-t j)).sub_const _
    exact ge_of_tendsto hconv (.of_forall fun N => hc.height_positive hd hh hn ht N n t)
  have hgrid := hsum 2001 Grid.point

  have hv₀ : V 0 = A := by simp [V]
  have hmeas : TwoHeights V C :=
    ⟨by rw [hv₀]; exact h₁.le, by rw [tendsto_nhds_unique (hv _) hb]; exact h₂.le⟩
  apply reject_increments hr.lower hr.upper hr.inner hr.shape hr.nonneg hr.centre
    hr.ratio hr.outer hmeas hgrid ha'
  intro x
  rw [hv₀]
  dsimp [V]
  rw [add_sub_cancel_left,sub_self,abs_zero]
  unfold bandCost
  positivity

end Kpz.Headline
