import Kpz.Profile.ScatterGaugeProductShift

/-!
# A spatial increment from fundamental rectangles

A rectangle of height one, width comparable to its assigned scale and
rapidity at most its width has a controlled ratio of spectral denominator
to variance. This lets each scale carry an arbitrary part of the desired
displacement, with independent rounding at every label.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum Kpz.LaxFamily
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut.Contact
open Scatter RectangleModule Optical Innovation Real

variable {n d m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {α : Type} [Fintype α] {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}
  {D B ρ : ℝ} {x : Fin m → α → Mark d} {c : Fin m → α → ℝ}
  {q Q : Matrix (Fin d) (Fin d) ℂ} (J : JointRows hS q Q κ)

namespace Scales

variable {s : ℕ} {u H : ℝ}

/-- Width is measured here in quantum lattice units. -/
def fundamental (hd : 2 ≤ d) (s : ℕ) (u : ℝ) : Mark d :=
  ((⟨0,by omega⟩,s-1),u)

lemma fundamental_variance (hd : 2 ≤ d) (hs : 1 ≤ s) (u : ℝ) :
    markVariance (fundamental hd s u) = gam d s := by
  simp only [fundamental,markVariance,Nat.sub_add_cancel hs,Nat.zero_add,rowVariance_one hd]

lemma fundamental_denom (hd : 2 ≤ d) (hs : 1 ≤ s) (u : ℝ) :
    markDenom (fundamental hd s u) = Wu s u := by
  simp only [fundamental,markDenom,Nat.sub_add_cancel hs,Nat.zero_add,rowDenom_one]

lemma fundamental_interval (hd : 2 ≤ d) (hs : 1 ≤ s) (hu : |u| ≤ s) :
    let y := fundamental hd s u
    (s:ℝ)^2 ≤ (d+1:ℝ)*markVariance y ∧ markVariance y ≤ (s:ℝ)^2 ∧
    markDenom y ≤ 2*(s:ℝ)^2 ∧
    (s:ℝ)/2 ≤ markRadius y ∧ markRadius y ≤ 2*(s:ℝ) := by
  intro y
  have h₁ : (1:ℝ) ≤ s := by exact_mod_cast hs
  have h₂ : 0 < (d:ℝ)+1 := by positivity
  have hg : ((s:ℝ)^2 ≤ (d+1:ℝ)*markVariance y) ∧ markVariance y ≤ (s:ℝ)^2 := by
    rw [show markVariance y = _ from fundamental_variance hd hs u,gam,
      mul_div_cancel₀ _ h₂.ne',div_le_iff₀ h₂]
    constructor
    · nlinarith [(show 0 ≤ (s:ℝ)*d by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ (s:ℝ)*(s-1) by nlinarith)
      (show 0 ≤ (d:ℝ) by positivity)]
  have hw : (s:ℝ)^2/4 ≤ markDenom y ∧ markDenom y ≤ 2*(s:ℝ)^2 := by
    rw [show markDenom y = _ from fundamental_denom hd hs u,Wu]
    constructor
    · nlinarith [sq_nonneg u]
    nlinarith [abs_nonneg u,sq_abs u]
  refine ⟨hg.1,hg.2,hw.2,?_,?_⟩ <;> nlinarith [mark_radius_sq y,mark_radius_ge y,
    hw.1,hw.2]

lemma fundamental_ratio (hd : 2 ≤ d) (hs : 1 ≤ s) (hu : |u| ≤ s) :
    2*markDenom (fundamental hd s u) ≤ 4*(d+1:ℝ)*markVariance (fundamental hd s u) := by
  obtain ⟨h₁,_,h₂,_⟩ := fundamental_interval hd hs hu
  linarith

variable {w : Fin m → α → ℕ} {v : Fin m → α → ℝ} {r : Fin m → α → ℤ}

def spatialRows (hd : 2 ≤ d) (w : Fin m → α → ℕ) (v : Fin m → α → ℝ) :=
  fun i j => fundamental hd (w i j) (v i j)

structure Widths (w : Fin m → α → ℕ) (v : Fin m → α → ℝ) (H : ℝ) : Prop where
  pos : ∀ i j, 1 ≤ w i j
  rapidity : ∀ i j, |v i j| ≤ w i j
  separated : ∀ i k, i < k → ∀ j l, 24*m*(w i j:ℝ) ≤ w k l
  size : ∀ i j, (w i j:ℝ) ≤ H

lemma Widths.bound (h : Widths w v H) (hd : 2 ≤ d) (i : Fin m) (j : α) :
    markDenom (spatialRows hd w v i j) ≤ 2*H^2 := by
  refine (fundamental_interval hd (h.pos i j) (h.rapidity i j)).2.2.1.trans ?_
  gcongr
  exact h.size i j

theorem Widths.scales (h : Widths w v H) (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hc : ∀ i, ∑ j, |c i j| ≤ B) :
    Scales (spatialRows hd w v) c (4*(d+1:ℝ)) B (1/(6*m)) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp := zero_lt_one.trans_le hm'
  have hb := (Finset.sum_nonneg (fun j _ => abs_nonneg _)).trans (hc ⟨0,hm⟩)
  refine ⟨by positivity,hb,by positivity,?_,
    fun i j => fundamental_ratio hd (h.pos i j) (h.rapidity i j),hc,?_⟩
  · rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  intro i k hik j l
  rw [one_div,le_inv_mul_iff₀ (by positivity)]
  have ha := (fundamental_interval hd (h.pos i j) (h.rapidity i j)).2.2.2.2
  have hb := (fundamental_interval hd (h.pos k l) (h.rapidity k l)).2.2.2.1
  unfold spatialRows
  linarith [mul_le_mul_of_nonneg_left ha hp.le,h.separated i k hik j l]

end Scales
end Kpz.Profile.Cut.Contact
