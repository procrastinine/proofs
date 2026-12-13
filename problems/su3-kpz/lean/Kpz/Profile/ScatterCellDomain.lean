import Kpz.Profile.ScatterDifferences

/-!
# Compact coordinates for a rounded cell

The rapidity u is represented by u/(M+|u|) and M/(M+|u|). These two
coordinates stay in a compact set even on the full rapidity axis. The
other three coordinates are a variable width, the center of a finite
difference, and its mesh, all in units of M.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Kpz.Profile.Scatter.Cell

abbrev Direction := ℝ × ℝ
abbrev Point := ℝ × ℝ × ℝ × Direction

def directions : Set Direction :=
  (Icc (-1) 1 ×ˢ Icc 0 1) ∩ {p | |p.1| + p.2 = 1}

def region (D : Set Direction) : Set Point :=
  Icc (1 / 4) 3 ×ˢ Icc (1 / 4) 3 ×ˢ Icc 0 (1 / 4) ×ˢ D

lemma compact_region : IsCompact (region directions) := by
  have h : IsCompact directions :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_eq (continuous_fst.abs.add continuous_snd) continuous_const)
  exact isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod h))

lemma convex_fiber (θ : Direction) : Convex ℝ (region {θ}) :=
  (convex_Icc _ _).prod ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_singleton θ)))

lemma fiber_subset {θ : Direction} (hθ : θ ∈ directions) : region {θ} ⊆ region directions :=
  fun _ h => ⟨h.1, h.2.1, h.2.2.1, (singleton_subset_iff.mpr hθ) h.2.2.2⟩

def direction (M u : ℝ) : Direction := (u / (M + |u|), M / (M + |u|))

lemma direction_mem {M : ℝ} (hm : 0 < M) (u : ℝ) : direction M u ∈ directions := by
  have h : 0 < M + |u| := by positivity
  rw [direction]
  have ha : |u / (M + |u|)| + M / (M + |u|) = 1 := by
    rw [abs_div, abs_of_pos h, ← add_div, add_comm, div_self h.ne']
  have hb : 0 ≤ M / (M + |u|) := by positivity
  exact ⟨⟨abs_le.mp (by linarith), hb, by linarith [abs_nonneg (u / (M + |u|))]⟩, ha⟩

def dx (f : Point → ℝ) (p : Point) := fderiv ℝ f p (1, 0, 0, 0, 0)

lemma dx_smooth {f : Point → ℝ} {p : Point} (h : ContDiffAt ℝ ∞ f p) :
    ContDiffAt ℝ ∞ (dx f) p :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

lemma hasDerivAt_slice {f : Point → ℝ} {x z h : ℝ} {θ : Direction}
    (hf : ContDiffAt ℝ ∞ f (x, z, h, θ)) :
    HasDerivAt (fun t => f (t, z, h, θ)) (dx f (x, z, h, θ)) x :=
  (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x (z, h, θ)))

structure Bounds (f : Point → ℝ) (B : ℝ) : Prop where
  positive : 1 ≤ B
  smooth : ∀ p ∈ region directions, ContDiffAt ℝ ∞ f p
  value : ∀ p ∈ region directions, |dx (dx f) p| ≤ B
  derivative : ∀ p ∈ region directions, ‖fderiv ℝ (dx (dx f)) p‖ ≤ B

theorem exists_bounds {f : Point → ℝ} (hf : ∀ p ∈ region directions, ContDiffAt ℝ ∞ f p) :
    ∃ B, Bounds f B := by
  have h (p : Point) (hp : p ∈ region directions) : ContDiffAt ℝ ∞ (dx (dx f)) p :=
    dx_smooth (dx_smooth (hf p hp))
  obtain ⟨b, hb⟩ := compact_region.exists_bound_of_continuousOn
    (f := dx (dx f)) (fun p hp => (h p hp).continuousAt.continuousWithinAt)
  obtain ⟨c, hc⟩ := compact_region.exists_bound_of_continuousOn
    (f := fderiv ℝ (dx (dx f))) (fun p hp =>
      ((h p hp).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt)
  refine ⟨max 1 (max b c), le_max_left _ _, hf, ?_, ?_⟩
  · intro p hp
    rw [← Real.norm_eq_abs]
    exact (hb p hp).trans (le_max_of_le_right (le_max_left _ _))
  intro p hp
  exact (hc p hp).trans (le_max_of_le_right (le_max_right _ _))

end Kpz.Profile.Scatter.Cell
