module

public import Mbl.Counting.QuasimodeWeak

/-!
# The order of limits for charge concentration in quasimodes

In the escape case a single small energy tolerance works in all large
boxes, uniformly over finer resolutions. Tightness reverses these
quantifiers. The interval width is fixed first, while the required
box size may depend on how finely we resolve energy.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.QuasimodeBox

open MeasureTheory Filter
open scoped Topology

variable {V : Type*} {X : V → QuasimodeBox} {l : Filter V}
    {ν : ℝ → Measure ℝ} [∀ t, IsProbabilityMeasure (ν t)] {r ε : ℝ}

theorem liminf_ge [l.NeBot] {η r a : ℝ} (h : ∀ᶠ j in l, a ≤ (X j).B η r) :
    a ≤ liminf (fun j => (X j).B η r) l :=
  le_liminf_of_le (isBoundedUnder_of_eventually_le
    (Eventually.of_forall fun j => (X j).B_le_one η r)).isCoboundedUnder_ge h

theorem liminf_le [l.NeBot] {η r a : ℝ} (h : ∀ᶠ j in l, (X j).B η r ≤ a) :
    liminf (fun j => (X j).B η r) l ≤ a :=
  liminf_le_of_frequently_le h.frequently
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun j => (X j).B_nonneg η r))

namespace Weak

variable [l.IsCountablyGenerated] [l.NeBot] (h : Weak X l ν)
include h

/-- For a fixed charge width and an escaping transfer, every
sufficiently fine energy resolution works in all sufficiently large boxes. -/
theorem escape_uniform (hs : Escape.SlidesOut ν) (hr : 0 ≤ r) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in l, ∀ η : ℝ, 0 ≤ η → η ≤ δ → (X j).B η r < ε := by
  obtain ⟨T, hT, hp⟩ := h.small hs r (by positivity : 0 < ε^2/8)
  refine ⟨ε/T, by positivity, ?_⟩
  filter_upwards [hp] with j hj
  intro η hη hd
  have hh : η*T ≤ ε := (le_div_iff₀ hT).mp hd
  have hb := (X j).forward hT hr hη
  by_contra! hbig
  have hu := (pow_le_pow_left₀ (half_pos hε).le
    (show ε/2 ≤ max ((X j).B η r - η*T/4) 0 from
      le_max_of_le_left (by linarith)) 2).trans hb
  split_ifs at hu <;> linarith [sq_nonneg ε]

/-- Every sequence of nonnegative tolerances tending to zero gives
vanishing optimal interval weight in the escape case. -/
theorem escape (hs : Escape.SlidesOut ν) (hr : 0 ≤ r) {η : V → ℝ}
    (hη : ∀ᶠ j in l, 0 ≤ η j) (hz : Tendsto η l (𝓝 0)) :
    Tendsto (fun j => (X j).B (η j) r) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hu⟩ := h.escape_uniform hs hr hε
  filter_upwards [hη, hz.eventually_lt_const hδ, hu] with j hj hd hh
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ((X j).B_nonneg _ _)]
  exact hh _ hj hd.le

/-- Positive mean concentration on any subsequence is inconsistent
with escape, even if the energies and intervals depend on the column. -/
theorem tight_of_positive (hd : Escape.SlidesOut ν ∨ IsTightMeasureSet (Set.range ν))
    (hr : 0 ≤ r) {η : V → ℝ} (hη : ∀ᶠ j in l, 0 ≤ η j) (hz : Tendsto η l (𝓝 0))
    (hp : 0 < limsup (fun j => (X j).B (η j) r) l) :
    IsTightMeasureSet (Set.range ν) :=
  hd.resolve_left fun hs => hp.ne (h.escape hs hr hη hz).limsup_eq.symm

/-- The charge width can be chosen independently of the energy
tolerance. A common box size works for all tolerances above any
prescribed positive lower bound. -/
theorem tight_uniform (hs : IsTightMeasureSet (Set.range ν)) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ j in l, ∀ η : ℝ, δ ≤ η → 1 - ε < (X j).B η r := by
  obtain ⟨R, hR, hp⟩ := h.large hs (by positivity : 0 < ε/8)
  let r := 8*R/ε
  have hr : 0 < r := by unfold r; positivity
  have hd : R/r = ε/8 := by unfold r; field_simp
  refine ⟨r, hr, fun δ hδ => ?_⟩
  let T := 8/(δ*ε)
  have hT : 0 < T := by unfold T; positivity
  have hu : 1/(T*δ) = ε/8 := by unfold T; field_simp
  filter_upwards [hp T hT] with j hj
  intro η hη
  have ha : 1/(T*η) ≤ ε/8 :=
    (one_div_le_one_div_of_le (by positivity : 0 < T*δ)
      (mul_le_mul_of_nonneg_left hη hT.le)).trans_eq hu
  linarith only [hε,hj,hd,ha,(X j).deficit hT (hδ.trans_le hη) hr hR.le]

/-- In the tight case, choose a finite charge interval width, then
the positive energy tolerance, then take the lower volume limit. -/
theorem tight (hs : IsTightMeasureSet (Set.range ν)) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ η : ℝ, 0 < η →
      1 - ε ≤ liminf (fun j => (X j).B η r) l := by
  obtain ⟨r,hr,hb⟩ := h.tight_uniform hs hε
  exact ⟨r, hr, fun η hη => liminf_ge ((hb η hη).mono fun _ hj => (hj η le_rfl).le)⟩

end Weak
end Mbl.Counting.QuasimodeBox
