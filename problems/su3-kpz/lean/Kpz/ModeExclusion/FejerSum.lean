import Kpz.ModeExclusion.GaugePacket

/-!
# Fourier weight of a rectangular sum

The weight is a sum of two squares. A finite difference in
each index gives the chord identity including at the zeros
of the denominator in the usual Fejér formula.
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology Kpz.Transport
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate.Clock
open scoped ENNReal

namespace Kpz.Profile.Gauge.Rectangular

variable {P R L h x y : ℝ} {j : ℕ}

def fejer (j : ℕ) (x : ℝ) :=
  ∑ i : Fin j, ∑ l : Fin j, cos (((l:ℝ)-i)*x)

lemma fejer_nonneg (j : ℕ) (x : ℝ) : 0 ≤ fejer j x := by
  have he : fejer j x =
      (∑ i : Fin j, cos (i*x))^2 + (∑ i : Fin j, sin (i*x))^2 := by
    simp only [fejer,sub_mul,cos_sub,sum_add_distrib,← Finset.sum_mul,
      ← Finset.mul_sum,sq]
  rw [he]
  positivity

private lemma telescope (f : ℕ → ℕ → ℝ) (j : ℕ) :
    (∑ i ∈ range j, ∑ l ∈ range j, ((f i l - f (i+1) l) -
      (f i (l+1) - f (i+1) (l+1)))) =
      f 0 0 - f j 0 - (f 0 j - f j j) := by
  have he (g : ℕ → ℝ) : ∑ i ∈ range j, (g i - g (i+1)) = g 0 - g j := by
    simpa only [← sum_neg_distrib,neg_sub] using congrArg Neg.neg (sum_range_sub g j)
  rw [sum_congr rfl (fun i _ => he (fun l => f i l - f (i+1) l)),
    sum_sub_distrib,he (fun i => f i 0),he (fun i => f i j)]

lemma fejer_chord (j : ℕ) (x : ℝ) :
    (2-2*cos x)*fejer j x = 2-2*cos (j*x) := by
  let f (i l : ℕ) := cos (((l:ℝ)-i)*x)
  have he (i l : ℕ) : (2-2*cos x)*f i l =
      (f i l-f (i+1) l)-(f i (l+1)-f (i+1) (l+1)) := by
    dsimp [f]
    push_cast
    rw [show ((l:ℝ)-(i+1))*x = (l-i)*x-x by ring,
      show ((l:ℝ)+1-i)*x = (l-i)*x+x by ring,
      show ((l:ℝ)+1-(i+1))*x = (l-i)*x by ring,cos_add,cos_sub]
    ring
  change (2-2*cos x)*(∑ i : Fin j, ∑ l : Fin j, f i l) = _
  simp_rw [Fin.sum_univ_eq_sum_range (f _) j]
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ l ∈ range j,f i l) j]
  simp only [Finset.mul_sum,he,telescope]
  simp [f]
  ring

end Kpz.Profile.Gauge.Rectangular
