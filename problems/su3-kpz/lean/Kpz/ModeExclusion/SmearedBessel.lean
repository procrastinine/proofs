import Kpz.Profile.WaveMomentumTent

/-!
# The sum of squared correlations of disjoint unit blocks

The covariance of an unsmeared input with a unit block has a cosine
multiplier. Orthogonality of the integer translates of the block
follows from its triangular overlap function. Completing the square
gives the bound for all finite sets of translates at once.
-/

noncomputable section
open Real MeasureTheory Filter Finset Topology Kpz.Transport Kpz.Profile
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate.Clock

namespace Kpz.ModeExclusion.Microscopic


variable {R : ℝ → ℝ}

private lemma tent_eq (j l : ℕ) :
    tent 1 ((l:ℝ)-j) = if j=l then 1 else 0 := by
  by_cases he : j=l
  · simp [tent,he]
  have hs : 1 ≤ |(l:ℝ)-j| := by
    rcases lt_or_gt_of_ne he with h|h
    · refine le_trans ?_ (le_abs_self _)
      rw [le_sub_iff_add_le,add_comm]
      exact_mod_cast (show j+1 ≤ l from h)
    refine le_trans ?_ (neg_le_abs _)
    rw [neg_sub,le_sub_iff_add_le,add_comm]
    exact_mod_cast (show l+1 ≤ j from h)
  rw [ite_eq_right he, tent, abs_one, max_eq_right (sub_nonpos.mpr hs)]

private lemma trig_square (A : Finset ℕ) (c : ℕ → ℝ) (i : ℕ) (p : ℝ) :
    ∑ j ∈ A, ∑ l ∈ A, (c j * c l)*cos (p*((l:ℝ)-j)) =
      (∑ j ∈ A, c j * cos (((i:ℝ)-j)*p))^2 +
      (∑ j ∈ A, c j * sin (((i:ℝ)-j)*p))^2 := by
  simp only [pow_two,Finset.sum_mul,Finset.mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  rw [show p*((l:ℝ)-j) = ((i:ℝ)-j)*p - ((i:ℝ)-l)*p by ring,cos_sub]
  ring

private lemma unit_bound (A : Finset ℕ) (c : ℕ → ℝ) (i : ℕ) (p r : ℝ) :
    ∑ j ∈ A, (2 * c j) * (cos (((i:ℝ)-j)*p)*r) ≤
      r^2 + ∑ j ∈ A, ∑ l ∈ A, (c j * c l)*cos (p*((l:ℝ)-j)) := by
  rw [trig_square A c i p]
  have he : ∑ j ∈ A, (2 * c j) * (cos (((i:ℝ)-j)*p)*r) =
      2*r*∑ j ∈ A, c j * cos (((i:ℝ)-j)*p) := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  linarith only [sq_nonneg (r-∑ j ∈ A, c j * cos (((i:ℝ)-j)*p)),
    sq_nonneg (∑ j ∈ A, c j * sin (((i:ℝ)-j)*p))]

private lemma cosine_int (h : Measurable R) (hb : ∀ p, |R p| ≤ 1) (x : ℝ) :
    Integrable (fun p => ‖1-phase (1*p)‖^2 * (cos (x*p) * R p)) momentumMeasure :=
  increment_integrable (by fun_prop) (fun p => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans (hb p)) 1

lemma response_sq_int (h : Measurable R) (hb : ∀ p, |R p| ≤ 1) :
    Integrable (fun p => ‖1-phase (1*p)‖^2 * R p^2) momentumMeasure :=
  increment_integrable (h.pow_const 2) (fun p => by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hb p)) 1

set_option maxHeartbeats 600000 in
theorem cosine_bessel (h : Measurable R) (hb : ∀ p, |R p| ≤ 1)
    (A : Finset ℕ) (i : ℕ) :
    ∑ j ∈ A, (cosineIncrement (fun p => cos (((i:ℝ)-j)*p) * R p) 1)^2 ≤
      cosineIncrement (fun p => R p^2) 1 := by
  let c (j : ℕ) := cosineIncrement (fun p => cos (((i:ℝ)-j)*p) * R p) 1
  let L (j : ℕ) (p : ℝ) := (2*c j) * (‖1-phase (1*p)‖^2 * (cos (((i:ℝ)-j)*p)*R p))
  let D (j l : ℕ) (p : ℝ) := (c j*c l) * (‖1-phase (1*p)‖^2 * cos (p*((l:ℝ)-j)))
  have hi (j : ℕ) : Integrable (L j) momentumMeasure :=
    (cosine_int h hb _).const_mul _
  have hd (j l : ℕ) : Integrable (D j l) momentumMeasure :=
    (increment_integrable (R:=fun p => cos (p*((l:ℝ)-j))) (by fun_prop)
      (fun _ => abs_cos_le_one _) 1).const_mul _
  have hj (j : ℕ) : Integrable (fun p => ∑ l ∈ A,D j l p) momentumMeasure :=
    integrable_finsetSum _ (fun _ _ => hd _ _)
  have hle : (∫ p, ∑ j ∈ A,L j p ∂momentumMeasure) ≤
      ∫ p, ‖1-phase (1*p)‖^2 * R p^2 + ∑ j ∈ A,∑ l ∈ A,D j l p ∂momentumMeasure := by
    refine integral_mono (integrable_finsetSum _ (fun _ _ => hi _))
      ((response_sq_int h hb).add (integrable_finsetSum _ (fun _ _ => hj _))) fun p => ?_
    have he := mul_le_mul_of_nonneg_left (unit_bound A c i p (R p))
      (sq_nonneg ‖1-phase (1*p)‖)
    simp only [mul_add,Finset.mul_sum] at he
    simpa only [L,D,mul_comm,mul_assoc,mul_left_comm] using he
  have he (j l : ℕ) : (∫ p, D j l p ∂momentumMeasure) =
      if j=l then c j^2 else 0 := by
    rw [show (∫ p, D j l p ∂momentumMeasure) =
      c j*c l*cosineIncrement (fun p => cos (p*((l:ℝ)-j))) 1 by
        unfold D cosineIncrement
        exact integral_const_mul _ _, cosine_tent,tent_eq]
    split
    · rename_i h'
      simp [h',pow_two]
    · simp
  have hL (j : ℕ) : (∫ p, L j p ∂momentumMeasure) = 2*c j^2 := by
    unfold L
    rw [integral_const_mul,pow_two,mul_assoc]
    rfl
  rw [integral_finsetSum _ (fun _ _ => hi _),
    integral_add (response_sq_int h hb) (integrable_finsetSum _ (fun _ _ => hj _)),
    integral_finsetSum _ (fun _ _ => hj _)] at hle
  have h' (j : ℕ) (h' : j ∈ A) : (∫ p, ∑ l ∈ A, D j l p ∂momentumMeasure) = c j^2 := by
    rw [integral_finsetSum _ (fun l _ => hd j l)]
    simp only [he,sum_ite_eq,ite_eq_left h']
  rw [sum_congr rfl h'] at hle
  simp only [hL,← Finset.mul_sum] at hle
  change ∑ j ∈ A, c j^2 ≤ _
  rw [cosineIncrement]
  linarith only [hle]

end Kpz.ModeExclusion.Microscopic
