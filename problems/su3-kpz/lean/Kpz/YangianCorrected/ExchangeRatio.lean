import Kpz.YangianCorrected.ExchangeWeights

/-!
# Consecutive sector equations

The first-order spectral pencil has a closed scalar recurrence on
neighboring spin sectors. It holds in either direction.
-/

noncomputable section
namespace Kpz.Yangian.Corrected.Fundamental.Braid

open Finset PowerSeries Jet Doublet
variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A] {d : ℝ} {t : ℕ}


lemma level_factor (u : ℂ) (v : ℂ) :
    pencil (2*Complex.I*u) (2*v) =
      C (2*Complex.I) * (C u-X*C (Complex.I*v)) := by
  rw [pencil,mul_sub,mul_left_comm (C (2*Complex.I)) X,← map_mul,← map_mul,
    ← mul_assoc (2*Complex.I) Complex.I,
    mul_assoc 2 Complex.I Complex.I,Complex.I_mul_I,mul_neg_one,neg_mul,map_neg,mul_neg,
    sub_neg_eq_add]

lemma step_equation (hd : 0 < d) (i : ℕ) :
    pencil ((2:ℂ)*Complex.I*d) (2*(totalSpin d (i+1):ℂ)) * eigenvalue d 1 (i+1) =
    pencil ((2:ℂ)*Complex.I*d) (-(2*(totalSpin d (i+1):ℂ))) * eigenvalue d 1 i := by
  rw [← mul_neg,level_factor,level_factor,mul_neg,map_neg,mul_neg,sub_neg_eq_add,
    eigenvalue,prod_range_succ,rationalStep,one_mul]
  let H := (totalSpin d (i+1):ℂ)
  let Z := C (d:ℂ)-X*C (Complex.I*H)
  have hz : constantCoeff Z ≠ 0 := by simp [Z,hd.ne']
  rw [show (C (2*Complex.I) * Z * ((∏ j ∈ range i, rationalStep d 1 j) *
      ((C (d:ℂ) + X*C (Complex.I*H)) * Z⁻¹))) =
      C (2*Complex.I) * (C (d:ℂ) + X*C (Complex.I*H)) *
        (∏ j ∈ range i, rationalStep d 1 j) * (Z*Z⁻¹) by ring,
      PowerSeries.mul_inv_cancel _ hz,mul_one]
  rfl

lemma total_diff (d : ℝ) (i : ℕ) :
    (totalCas d (i+1):ℂ) - (totalCas d i:ℂ) = 2*(totalSpin d (i+1):ℂ) := by
  simp only [totalCas,totalSpin,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat,Nat.cast_add_one,Complex.ofReal_natCast]
  ring

lemma equations (hd : 0 < d) (i j : ℕ)
    (he : i = j ∨ i+1 = j ∨ j+1 = i) :
    pencil ((2:ℂ)*Complex.I*d) ((totalCas d j:ℂ)-(totalCas d i:ℂ)) * eigenvalue d 1 j =
    pencil ((2:ℂ)*Complex.I*d) (-((totalCas d j:ℂ)-(totalCas d i:ℂ))) * eigenvalue d 1 i := by
  rcases he with rfl|rfl|rfl
  · rw [sub_self,neg_zero]
  · rw [total_diff,step_equation hd]
  · rw [← neg_sub (totalCas d (j+1):ℂ),total_diff,neg_neg,step_equation hd]

lemma pencil_times (x : A) (a b : ℂ) :
    times (pencil a b) x = pencil (a • x) (b • x) := by
  rw [pencil,times_add,times_X,times_C,times_C,pencil]

omit [NormedAlgebra ℂ A] in
lemma pencil_sandwich (x y a b : A) :
    C x * pencil a b * C y = pencil (x*a*y) (x*b*y) := by
  rw [pencil,mul_add,add_mul,← map_mul,← map_mul,← mul_assoc (C x) X,← X_mul,
    mul_assoc X,mul_assoc X,← map_mul,← map_mul,pencil]

lemma stable_projectors {g : Triple A} {P : Fin (t+1) → A}
    (h : ∀ i a, Commute (g a) (P i)) :
    Stable g (exchangeSeries P d 1) := by
  apply stable_of_coeff
  intro n a
  rw [exchangeSeries,map_sum]
  refine Commute.sum_left _ _ _ fun i _ => ?_
  rw [times,coeff_mk]
  exact (h i a).symm.smul_left _

end Kpz.Yangian.Corrected.Fundamental.Braid

