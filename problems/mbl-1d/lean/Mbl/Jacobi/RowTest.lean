module

public import Mbl.Jacobi.FullGreen
public import Mbl.Jacobi.PoleTest
public import Mbl.Jacobi.Laurent

/-!
# A quantitative test on a single row of the resolvent

At two prescribed sites x and y, suppose that for each possible
coefficient there is a differently weighted mode with appreciable
amplitude at both sites. Some derivative of the x row of the weighted
resolvent, multiplied by the square of its x,y entry, must then be large.
The order is determined by the size of the alphabet.
-/

@[expose] public section
noncomputable section

open Finset

namespace Mbl.Jacobi.Modes

variable {n : ℕ} {A : Chain n} {d : Fin n → ℝ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (S : Modes A) (P : Poles S.e d R) {M L D w b t : ℝ} {s : Finset ℝ} {x y q : ℕ}

/-- Residue of the k-th coefficient in the row test, with the positive
combinatorial multiplicity divided out. -/
def rowMoment (x y k j : ℕ) := P.L ((S.full P).g x y ^ 2 *
  (S.full P).g x x ^ k * (S.full P).g x j)

def residueCost (n : ℕ) (M L w : ℝ) := 1 + w + 2*n*gapCost n M L

def rowCost (m n q : ℕ) (M L w D : ℝ) :=
  (1 + Hermite.momentCost m n q M L (residueCost n M L w) D) ^ (2*q) *
    (Poles.step n (gapCost n M L) ^ q * n)

lemma row_moments (h : Hermite.Separated S.e M L) (hb : 0 ≤ b)
    (hh : ∀ k < q, ∀ j, 1 ≤ j → j ≤ n → |S.rowMoment P x y k j| ≤ b)
    (ht : Poles.step n (gapCost n M L) ^ q * (n * b) ≤ t ^ (2*q)) :
    Hermite.MomentBound S.e d (fun i => S.projection x y i ^ 2)
      (Poles.slopes S.e (S.projection x y)) (fun i => S.u i x) q t := by
  refine P.moment_bound h.gap (fun i => S.amplitude i x) (by positivity : 0 ≤ n*b)
    (fun k hk i => ?_) (by simpa only [Fintype.card_fin] using ht)
  have hrow := S.row_bound P ((S.full P).g x y ^ 2 * (S.full P).g x x ^ k)
    x (hh k hk) i
  rw [S.full_diag] at hrow
  exact hrow

variable [NeZero n]

/-- For a fixed finite occupation alphabet the row loss is exponential
in n and polynomial in the reciprocal product separation and visibility. -/
theorem row_test (h : Hermite.Separated S.e M L) (hw : 0 ≤ w) (hD : 0 ≤ D)
    (hd : ∀ i, d i ∈ s) (hspan : ∀ i, ∀ a ∈ s, |d i - a| ≤ w)
    (hv : Hermite.Visible d (fun i => S.projection x y i ^ 2) s D)
    (hq : q + 2 = 2 * s.card) (hb : 0 ≤ b)
    (hh : ∀ k < q, ∀ j, 1 ≤ j → j ≤ n → |S.rowMoment P x y k j| ≤ b) :
    1 < rowCost s.card n q M L w D * b := by
  have hM := h.radius
  have hL := h.scale
  let r := residueCost n M L w
  let c := Hermite.momentCost s.card n q M L r D
  have hc : 0 ≤ c := by
    have hl := h.loss_nonneg (q+2)
    rw [Fintype.card_fin] at hl
    have := Hermite.nodeCost_nonneg n q hM r
    unfold c Hermite.momentCost Hermite.testCost
    positivity
  have hgap : 0 ≤ gapCost n M L := by unfold gapCost; positivity
  have hx : 0 ≤ 2*n*gapCost n M L := by positivity
  have hr : 1 ≤ r := by unfold r residueCost; linarith
  have hg := h.gap
  rw [Fintype.card_fin] at hg
  have hg' := hg.controlled (S.projection_le x y) (fun i => S.amplitude i x) hd hr
    (by rw [Fintype.card_fin]; unfold r residueCost; linarith)
    (fun i a ha => (hspan i a ha).trans (by unfold r residueCost; linarith))
  by_contra! hz
  let t := (1 + c)⁻¹
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right hc)
  have hsmall : Poles.step n (gapCost n M L) ^ q * (n*b) ≤ t ^ (2*q) := by
    change (1+c)^(2*q) * (Poles.step n (gapCost n M L)^q * n) * b ≤ 1 at hz
    rw [mul_assoc, mul_assoc] at hz
    unfold t
    rw [inv_pow, ← one_div, le_div_iff₀' (by positivity)]
    exact hz
  have hv' := Hermite.moment_test h hg' hD hv hq ht ht' (S.row_moments P h hb hh hsmall)
  rw [Fintype.card_fin] at hv'
  exact (not_le_of_gt (show c * t < 1 by
    rw [show t = (1+c)⁻¹ from rfl, ← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith)) hv'

end Mbl.Jacobi.Modes
