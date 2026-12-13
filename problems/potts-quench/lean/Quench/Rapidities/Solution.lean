module

public import Quench.Rapidities.System
public import Quench.Rapidities.StaircaseTail
public import Quench.Bethe.PhaseCritical
public import Quench.Bethe.DressedSlope

/-!
# From the actual trigonometric equations to the analytic estimates
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

abbrev DressAt (γ : ℝ) :=
  Dressing (phaseDensity γ (1/2)) (phaseDensity γ 1) (phaseP γ)

abbrev DressingFamily := ∀ γ : ℝ, 0 ≤ γ → γ ≤ π/2 → DressAt γ

theorem phase_positive {γ : ℝ} (hg : γ ∈ Set.Icc 0 (π/2)) :
    PositiveSmoothing (smoothing (phaseP γ)) :=
  ⟨phaseP γ,rfl,phaseP_integrable hg.1 hg.2,
    (phaseP_diff hg.1 hg.2).continuous.measurable,phaseP_nonneg hg.1 hg.2,phaseP_unit hg.1 hg.2⟩

variable {p : ℝ × ℝ}

namespace Good

variable (h : Good p u) (hp : p ∈ region) (d : DressAt p.1)

include h hp d

theorem filled :
    Filled (phaseDensity p.1 (1/2)) (phaseDensity p.1 1) (smoothing (phaseP p.1))
      u (ray p.1 u) p.2 := by
  have hg := region_gamma hp
  have hc := (region_twist hp).le
  have hs := d.dressed_slope u (ray p.1 u) (ray_deriv hg u) (h.bounded hp)
  refine ⟨h.ordered,h.root,h.bound,?_,ray_deriv hg u,hs⟩
  refine (phase_critical d hg.1 hg.2).discrepancy_integrable (phase_positive hg) u
    (ray_top hg _) (fun x => ?_) (fun x => ?_)
  · have ht := h.bound x
    unfold deviation at ht
    rw [norm_eq_abs]
    have hu := abs_sub_le (discrepancy u (ray p.1 u) x) p.2 0
    rw [sub_zero,sub_zero] at hu
    linarith
  · exact (ray_diff hg u x).hasDerivAt.congr_deriv (hs x)

theorem crossing {j : Fin n} (he : ray p.1 u x = quantum j + p.2) :
    0 < deriv (ray p.1 u) x :=
  (phase_critical d hp.1.1 hp.1.2).crossing (phase_positive hp.1)
    (h.filled hp d) (region_twist hp) he

theorem outer (x : ℝ) :
    -(n:ℝ)/2 - (1/2-p.2) < ray p.1 u x ∧ ray p.1 u x < n/2 + (1/2+p.2) :=
  (phase_critical d hp.1.1 hp.1.2).outer (phase_positive hp.1)
    (h.filled hp d) (region_twist hp) x

theorem confined (j : Fin n) :
    (1/2-|p.2|)/2 ≤ 2*(n:ℝ)*tail |u j| :=
  (phase_critical d hp.1.1 hp.1.2).confine (phase_positive hp.1)
    (h.filled hp d) (region_twist hp) j

end Good

theorem bounded_solutions (d : DressingFamily) (n : ℕ) {b : ℝ} (hb : b < 1/2) :
    ∃ A : ℝ, 0 < A ∧ ∀ p ∈ region, |p.2| ≤ b → ∀ u : Fin n → ℝ,
      Good p u → ∀ j, |u j| < A := by
  obtain ⟨A,hA⟩ := compact_roots n hb
  refine ⟨max A 1,lt_max_of_lt_right zero_lt_one,?_⟩
  intro p hp hc u hu j
  let d' := d p.1 hp.1.1 hp.1.2
  exact (hA (phase_critical d' hp.1.1 hp.1.2) (phase_positive hp.1)
    (hu.filled hp d') hc j).trans_le (le_max_left _ _)

end Quench.Bethe
end
