import Kpz.Profile.JetGreen

/-!
# A row integral as an exact sum of edge fluxes

Test the imaginary parts of all rows against one bounded real
observable. The contribution of a width depends only on the rows
there and at its two neighbours. The error at the smallest width
contains the prescribed momentum or frequency.
-/

noncomputable section
open Real Set Filter MeasureTheory
namespace Kpz.Profile.Cut.Jet

open Scatter.Cell

variable {d : ℕ} {M : ℝ}

structure Response (d : ℕ) where
  p : RowIndex d → ℝ → ℝ
  measurable : ∀ i, Measurable (p i)
  bound : ∀ i u, |p i u| ≤ 1

namespace Response

variable (p : Response d) (a : Fin (d-1)) (j : Fin 2)

/-- Contribution from a width m+1, evaluated on the row of width n+1. -/
def pair (m n : ℕ) : ℝ :=
  ∫ u, widthGreen d (height a) j ((m:ℝ)+1) u * p.p (a,n) u

def forward (n : ℕ) := p.pair a j n (n+1)
def backward (n : ℕ) := p.pair a j (n+1) n
def flux (n : ℕ) := ∑ a : Fin (d-1), (p.forward a j n - p.backward a j n)

lemma integrable (m n : ℕ) :
    Integrable (fun u => widthGreen d (height a) j ((m:ℝ)+1) u * p.p (a,n) u) :=
  integrable_weighted_at (widthGreen_integrable (height_pos a) (by simp) d j)
    p.measurable p.bound (a,n)

/-- The lower edge is absent in the first row because the cutoff
is constant there. -/
lemma band_term (C : Cutoff) (hm : 4 ≤ M) (n : ℕ) :
    (∫ u, density C j M ((a,n),u) * p.p (a,n) u) =
      (previous (mask C M) n - mask C M n) * previous (p.forward a j) n +
        (mask C M (n+1) - mask C M n) * p.backward a j n := by
  have hc : (0:ℝ) < M := positive_scale hm
  unfold density widthWeight backward pair
  change (∫ u, ((C.atScale M ((n:ℝ)+1-1) - C.atScale M ((n:ℝ)+1)) *
      widthGreen d (height a) j ((n:ℝ)+1-1) u +
      (C.atScale M ((n:ℝ)+1+1) - C.atScale M ((n:ℝ)+1)) *
      widthGreen d (height a) j ((n:ℝ)+1+1) u) * p.p (a,n) u) = _
  cases n with
  | zero =>
    simp only [Nat.cast_zero, Nat.cast_succ, zero_add, sub_self,
      C.scale_left hc (by linarith : (0:ℝ) ≤ M),
      C.scale_left hc (by linarith : (1:ℝ) ≤ M), zero_mul, previous, mul_zero, mask, mul_assoc]
    exact integral_const_mul _ _
  | succ n =>
    simp only [previous, mask, forward, pair, Nat.cast_succ, add_sub_cancel_right,
      add_mul, mul_assoc]
    have hi := p.integrable a j (n+1+1) (n+1)
    simp only [Nat.cast_succ] at hi
    rw [integral_add ((p.integrable a j n (n+1)).const_mul _) (hi.const_mul _)]
    simp only [integral_const_mul]

def average (C : Cutoff) (j : Fin 2) (M : ℝ) :=
  ∫ r, density C j M r * p.p r.1 r.2 ∂rowMeasure d

lemma flux_diff (n : ℕ) :
    divergence (p.flux j) n =
    ∑ a : Fin (d-1), divergence (p.forward a j - p.backward a j) n := by
  cases n <;> simp [divergence, previous, flux, Finset.sum_sub_distrib]

theorem band_eq (C : Cutoff) (hm : 4 ≤ M)
    (hi : Integrable (fun r => density C j M r * p.p r.1 r.2) (rowMeasure d)) :
    p.average C j M =
    ∑ n ∈ Finset.range ⌊3*M⌋₊, mask C M n * divergence (p.flux j) n := by
  rw [average, row_integral hi]
  have hs := row_sum (d := d) (f := fun i => ∫ u, density C j M (i,u) * p.p i u)
    (by linarith : 1 ≤ M) (fun i hn => ?_)
  · rw [hs.tsum_eq, rowSupport, Finset.sum_product]
    simp_rw [p.band_term _ j C hm, mask_telescope C hm, p.flux_diff, Finset.mul_sum]
    exact Finset.sum_comm
  · simp only [density, widthWeight_zero C d _ j (positive_scale hm) hn, zero_mul, integral_zero]

end Response
end Kpz.Profile.Cut.Jet
