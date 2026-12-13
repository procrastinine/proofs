module

public import Quench.Rapidities.Dressed

/-!
# A positive convolution representation for each side of the filled interval
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

/-- In addition to the identities of `CriticalKernel`, root continuation
requires a nonnegative averaging representation of its resolvent. -/
def PositiveSmoothing (R : ℝ → ℝ) : Prop :=
  ∃ P : ℝ → ℝ, R = smoothing P ∧ Integrable P ∧ Measurable P ∧
    (∀ y, 0 ≤ P y) ∧ (∫ y, P y) ≤ 1

theorem PositiveSmoothing.nonneg (hp : PositiveSmoothing R) (x : ℝ) : 0 ≤ R x := by
  obtain ⟨_,rfl,_,_,h₀,_⟩ := hp
  exact smoothing_nonneg h₀ x

theorem CriticalKernel.half (g : CriticalKernel ξ K R m) (hp : PositiveSmoothing R) :
    m ≤ 1/2 := by
  obtain ⟨P,rfl,hi,_,_,h₁⟩ := hp
  rw [← g.mass,smoothing_mass hi]
  linarith

/-- A one-sided test includes the phase and its derivative with the
same unit-valued weight. Reflecting the staircase gives the opposite side. -/
structure Side (R : ℝ → ℝ) (L b m x y dy : ℝ) : Prop where
  witness : ∃ W : ℝ → ℝ, Measurable W ∧ (∀ t, W t ∈ Set.Icc (0:ℝ) 1) ∧
    (∫ t, R (x-t)*W t) = y-L*cumulative x + b*m ∧
    dy = L*density x + ∫ t, deriv R (x-t)*W t

namespace CriticalKernel

variable (g : CriticalKernel ξ K R m) (h : Filled ξ K R u z c)

include g

theorem side {D : ℝ → ℝ} {L dy : ℝ} (hd : Measurable D) (hn : ∀ t, ‖D t‖ ≤ 1)
    (hw : ∀ t, D t + b ∈ Set.Icc (0:ℝ) 1)
    (hy : y = L*cumulative x + ∫ t, R (x-t) * D t)
    (hs : dy = L*density x + ∫ t, deriv R (x-t) * D t) :
    Side R L b m x y dy := by
  refine ⟨fun t => D t+b,hd.add measurable_const,hw,?_,?_⟩
  · have hi := g.resolvent.comp_sub_left x
    simp only [mul_add]
    rw [integral_add (hi.mul_bdd hd.aestronglyMeasurable (.of_forall hn)) (hi.mul_const _),
      integral_mul_const,integral_sub_left_eq_self,g.mass]
    linarith
  · have hi := g.derivative.comp_sub_left x
    simp only [mul_add]
    rw [integral_add (hi.mul_bdd hd.aestronglyMeasurable (.of_forall hn)) (hi.mul_const _),
      integral_mul_const,integral_sub_left_eq_self,g.derivative_mass,zero_mul,add_zero]
    exact hs

include h

theorem right (hc : |c| ≤ 1/2) (x : ℝ) :
    Side R (2*(n:ℝ)) (1/2-c) m x (z x) (deriv z x) := by
  refine g.side h.measurable_D (h.bound_D hc) (fun t => ?_) (g.dressed_phase h x) (h.dressed x)
  have ht := abs_le.mp (h.bound t)
  unfold deviation at ht
  constructor <;> linarith

theorem left (hc : |c| ≤ 1/2) (x : ℝ) :
    Side R (2*(n:ℝ)) (1/2+c) m (-x) (-z x) (deriv z x) := by
  let D (t : ℝ) := -discrepancy u z (-t)
  have hd : Measurable D := (h.measurable_D.comp measurable_neg).neg
  have hn : ∀ t, ‖D t‖ ≤ 1 := fun t => by rw [show D t = _ by rfl,norm_neg];exact h.bound_D hc _
  refine g.side hd hn (fun t => ?_) ?_ ?_
  · have ht := abs_le.mp (h.bound (-t))
    unfold deviation at ht
    unfold D
    constructor <;> linarith
  · rw [g.dressed_phase h,cumulative_neg,← integral_neg_eq_self (fun t => R (-x-t) * D t) volume]
    have he (t : ℝ) : R (-x - -t) = R (x-t) := by rw [neg_sub_neg,← neg_sub x,g.evenR]
    simp only [he,D,neg_neg,mul_neg,integral_neg]
    ring
  · rw [h.dressed,density_neg,← integral_neg_eq_self (fun t => deriv R (-x-t) * D t) volume]
    have he (t : ℝ) : deriv R (-x - -t) = -deriv R (x-t) := by rw [neg_sub_neg,← neg_sub x,g.odd]
    simp only [he,D,neg_neg,neg_mul_neg]

end CriticalKernel

end Quench.Bethe
end
