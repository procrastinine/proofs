module

public import Kpz.Profile.WaveMomentumSpatial

/-!
# Positivity of the sum over pairs without a spectral limit

For an ordered pair of points the integrand includes a sine term.
It changes sign on reversing the pair. The surviving cosine sum is
the squared modulus of an exponential sum, multiplied by a nonnegative
factor. Thus the positivity applies directly to the cut variables.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Clock

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω}

private def excessAt (p v x : ℝ) :=
  ‖phase (x*p) - phase v‖^2 - ‖1 - phase (x*p)‖^2

private lemma excess_sum (n : ℕ) (t : Fin n → ℝ) (p v : ℝ) :
    0 ≤ ∑ i, ∑ j, excessAt p v (t i - t j) := by
  have h (x : ℝ) : excessAt p v x =
      2*(1-cos v)*cos (x*p) - 2*sin v*sin (x*p) := by
    rw [excessAt,← show phase 0 = 1 by simp [phase],chord,chord,zero_sub,cos_neg,cos_sub]
    ring
  have he : (∑ i, ∑ j, excessAt p v (t i - t j)) =
      2*(1-cos v)*((∑ i, cos (t i*p))^2 + (∑ i, sin (t i*p))^2) := by
    simp only [h,sub_mul,cos_sub,sin_sub,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      ← Finset.mul_sum,← Finset.sum_mul]
    ring
  rw [he]
  exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (cos_le_one _))) (by positivity)

/-- The sum includes the diagonal and allows repeated points. -/
theorem positive (hm : ∀ u, Measurable (D.p u)) (hf : D.Finite) (hs : ScaleLaw D)
    (hc : UnitCost D) (n : ℕ) (t : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, (D.limitNorm (t i-t j)^2 - |t i-t j|) := by
  let U := fun x y => excessAt (D.p 0 y) (D.ω y) x
  have h (x : ℝ) : Integrable (U x) D.ν ∧
      D.limitNorm x^2 - |x| = ∫ y, U x y ∂D.ν := by
    obtain ⟨hi,he⟩ := single_abs hm hs hc x
    have hj := (memLp_two_iff_integrable_sq_norm (hf.1 x).aestronglyMeasurable).mp (hf.1 x)
    rw [Cut.limitNorm,second_norm (hf.1 x),← he,← integral_sub hj hi]
    exact ⟨hj.sub hi,rfl⟩
  have hj (i : Fin n) : Integrable (fun y => ∑ j, U (t i - t j) y) D.ν :=
    integrable_finsetSum _ (fun j _ => (h (t i - t j)).1)
  have he (i : Fin n) : (∑ j, (D.limitNorm (t i-t j)^2 - |t i-t j|)) =
      ∫ y, ∑ j, U (t i - t j) y ∂D.ν := by
    rw [integral_finsetSum _ (fun j _ => (h (t i - t j)).1)]
    exact Finset.sum_congr rfl fun j _ => (h (t i - t j)).2
  simp_rw [he]
  rw [← integral_finsetSum _ (fun i _ => hj i)]
  exact integral_nonneg (fun y => excess_sum n t (D.p 0 y) (D.ω y))

end Kpz.Profile.UniformColour.Certificate.Clock
