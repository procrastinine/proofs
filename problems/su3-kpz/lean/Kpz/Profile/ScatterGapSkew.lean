import Kpz.Profile.ScatterGapTensors

/-!
# Extracting the spin commutator by skew symmetry

Commuting the quadratic relation with a tensor component produces
two first spin derivatives, each multiplied by a gate entry. The
derivatives are antisymmetric in their two indices. Consequently
three cyclic permutations isolate any one derivative times any gate
entry, with only gate commutators as error terms.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily

namespace Kpz.Profile.Scatter.Gap

open Casimir

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ} [NeZero d]
  {W S X : Tensor ι d} {ρ L : ℝ}

def term (W S X : Tensor ι d) (p q r : Index d) :=
  block W p * deriv S X q r

def cyclicPair (W S X : Tensor ι d) (p q r : Index d) :=
  term W S X p q r + term W S X q r p

lemma ad_right_leibniz (A B C : Matrix ι ι ℂ) :
    adM (A * B) C = A * adM B C + adM A C * B := by
  simp only [adM_apply'']
  noncomm_ring

lemma ad_right_sub (A B C : Matrix ι ι ℂ) :
    adM (A - B) C = adM A C - adM B C := by
  simp only [adM_apply'']
  noncomm_ring

lemma ad_right_smul (z : ℂ) (A B : Matrix ι ι ℂ) :
    adM (z • A) B = z • adM A B := by
  rw [adM_apply'', adM_apply'', Matrix.smul_mul, Matrix.mul_smul, smul_sub]

lemma Quadratic.linearized (h : Quadratic W S ρ L) (hx : Covariant S X) (p q r : Index d) :
    let i : Index d := (q.1,p.2)
    let j : Index d := (p.1,q.2)
    cyclicPair W S X p q r =
      block S p * deriv W X q r - deriv W X p r * block S q -
        (ρ:ℂ) • (adM (block W i) (deriv W X j r) -
          adM (block W j) (deriv W X i r)) -
        adM (block W q) (deriv S X p r) := by
  intro i j
  have h₁ : (ρ:ℂ) • adM (block W i) (block W j) =
      block S p * block W q - block W p * block S q := h.rtt _ _ _ _
  have h₂ := congrArg (fun M => adM M (block X r)) h₁
  rw [ad_right_smul, ad_right_sub, ad_right_leibniz, ad_right_leibniz] at h₂
  rw [cyclicPair, term, term, hx.skew r p, Matrix.mul_neg]
  unfold deriv
  rw [ad_bracket, ← adM_apply'', h₂, adM_apply'' (block W q) (adM _ _)]
  abel

end Kpz.Profile.Scatter.Gap
