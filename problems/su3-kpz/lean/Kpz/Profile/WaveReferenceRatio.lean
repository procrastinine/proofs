module

public import Kpz.Profile.WavePainleveSamples
public import Kpz.Profile.WaveUniformRatio
public import Kpz.Profile.WaveUniformShape

/-!
# Normalizing the reference heights

The values at the rational arguments follow from differential equations
and boundary conditions at infinity. Spatial Lipschitz continuity moves
the arguments to the points specified by the true heights at zero.

-/

@[expose] public section

noncomputable section

open Set

namespace Kpz.Profile.UniformColour.Certificate.Reference

open Painleve

variable {C w : ℝ → ℝ}

/-- Without the distribution factor the integral is half of the
limiting colour variance at twice the argument. -/
def ColourLaw (C : ℝ → ℝ) : Prop :=
  ∀ y ∈ Icc (0:ℝ) 2.31, ReferenceIntegral 0 y (C (2*y)/2)

/-- In stationary KPZ units the integral is the full height. -/
def KpzLaw (w : ℝ → ℝ) : Prop :=
  ∀ y ∈ Icc (0:ℝ) 2.31, ReferenceIntegral 1 y (potential w 1 y)

theorem ColourLaw.origin (h : ColourLaw C) :
    0.6223854692313 ≤ C 0 / 2 ∧ C 0 / 2 ≤ 0.6223854692316 := by
  have he := h 0 (by norm_num)
  rw [mul_zero] at he
  obtain ⟨hu,hv⟩ := abs_le.mp (ColourZero.height he)
  constructor <;> linarith only [hu,hv]

theorem KpzLaw.origin (h : KpzLaw w) :
    0.5751972391296 ≤ potential w 1 0 ∧ potential w 1 0 ≤ 0.5751972391299 := by
  obtain ⟨hu,hv⟩ := abs_le.mp (KpzZero.height (h 0 (by norm_num)))
  constructor <;> linarith only [hu,hv]

lemma shift {V : ℝ → ℝ} {x y a : ℝ}
    (hl : ∀ x y, |V x - V y| ≤ |x-y|) (hu : -a ≤ x-y) (hv : x-y ≤ a) :
    -a ≤ V x - V y ∧ V x - V y ≤ a := abs_le.mp ((hl x y).trans (abs_le.mpr ⟨hu,hv⟩))

theorem ColourLaw.ratio (h : ColourLaw C) (hl : ∀ x y, |C x - C y| ≤ |x-y|) :
    0.1572757655 ≤ normalized C ∧ normalized C ≤ 0.1572757657 := by
  have ⟨ha,hb⟩ := h.origin
  have hp : 0 < C 0 := by linarith only [ha]
  let y := (871339656924003:ℝ) / 1000000000000000
  have ⟨hu,hv⟩ := abs_le.mp (ColourInner.height (h y (by unfold y; norm_num)))
  have ⟨hs,ht⟩ := shift hl
    (x := 7*C 0/5) (y := 2*y) (a := 6/10^13)
    (by unfold y; linarith only [ha]) (by unfold y; linarith only [hb])
  unfold normalized
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  unfold y at *
  constructor <;> linarith only [ha,hb,hu,hv,hs,ht]

theorem KpzLaw.ratio (h : KpzLaw w) (hW : Shape w) (hw : ∀ x, 0 ≤ w x) :
    0.159887609 < normalized (potential w 1) ∧ normalized (potential w 1) < 0.159887610 := by
  have ⟨ha,hb⟩ := h.origin
  have hp : 0 < potential w 1 0 := by linarith only [ha]
  let y := (805276134781629:ℝ) / 1000000000000000
  have ⟨hu,hv⟩ := abs_le.mp (KpzInner.height (h y (by unfold y; norm_num)))
  have ⟨hs,ht⟩ := shift (hW.potential_lipschitz hw (integrable_of_height hp) 1)
    (x := 7*potential w 1 0/5) (y := y) (a := 3/10^13)
    (by unfold y; linarith only [ha]) (by unfold y; linarith only [hb])
  unfold normalized
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
  unfold y at *
  constructor <;> linarith only [ha,hb,hu,hv,hs,ht]

theorem KpzLaw.four (h : KpzLaw w) (hW : Shape w) (hw : ∀ x, 0 ≤ w x) :
    let a := potential w 1 0
    0.000142 < (potential w 1 (4*a) - 4*a) / a ∧
      (potential w 1 (4*a) - 4*a) / a < 0.000144 := by
  have ⟨ha,hb⟩ := h.origin
  have hp : 0 < potential w 1 0 := by linarith only [ha]
  let y := (2300788956518941:ℝ) / 1000000000000000
  have ⟨hu,hv⟩ := abs_le.mp (KpzOuter.height (h y (by unfold y; norm_num)))
  have ⟨hs,ht⟩ := shift (hW.potential_lipschitz hw (integrable_of_height hp) 1)
    (x := 4*potential w 1 0) (y := y) (a := 8/10^13)
    (by unfold y; linarith only [ha]) (by unfold y; linarith only [hb])
  dsimp only
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
  unfold y at *
  constructor <;> linarith only [ha,hb,hu,hv,hs,ht]

end Kpz.Profile.UniformColour.Certificate.Reference
