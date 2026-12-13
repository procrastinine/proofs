module

public import Quench.Three.Fusion.ChargedValue
public import Quench.Three.Contour.DilogGolden

/-!
# Exact scalar values in both sectors and on both plateaux

All logarithms use the branches of the finite-segment formula. The
two possible plateau values solve the quadratic equation, so their
dilogarithms reduce to the same Rogers value with different signs.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Contour Inversion Complex

namespace Frame

variable {n : ℕ} {L : Level n} {β : Bulk ell} {z t : ℂ} (D : Frame)

open Real (goldenRatio goldenConj)

theorem frequency_sq : frequency^2 = -(Real.pi:ℂ)^2 := by
  rw [frequency,mul_pow,I_sq,mul_neg_one]

theorem neutralNumber_eq : neutralNumber = -5*(Real.pi:ℂ)^2/3 := by
  have h₂ := rogers_landen (z := 2) (by norm_num)
  have h₃ := rogers_landen (z := 3) (by norm_num)
  have h₄ : log 4 = 2*log 2 := by
    rw [show (4:ℂ) = 2*2 by norm_num,log_positive_mul (by norm_num) (by norm_num),two_mul]
  rw [show (1:ℂ)+2=3 by norm_num] at h₂
  rw [show (1:ℂ)+3=4 by norm_num,h₄] at h₃
  unfold neutralNumber leftValue core auxiliary negativeLog
  rw [show (1:ℂ)-(-2)=3 by norm_num,show (1:ℂ)-(-3)=4 by norm_num,h₄]
  linear_combination rogers_neutral - 2*h₂ - h₃ + 2*frequency_sq

open Classical in
theorem endNumber_eq (L : Level n) :
    endNumber L = if L.Neutral then -5*(Real.pi:ℂ)^2/3 else -(Real.pi:ℂ)^2/3 := by
  unfold endNumber
  rw [neutralNumber_eq,offset_eq]
  split
  · rfl
  ring

def centreLog (x : ℂ) := if 0 < x.re then negativeLog x else log (-x)

def plateauNumber (x : ℂ) :=
  core (-x) (-x) (centreLog x) (centreLog x) (centreLog x + centreLog x)

theorem negative_plateau :
    plateauNumber goldenConj = -(Real.pi:ℂ)^2/5 := by
  have hp : ¬0 < (goldenConj:ℂ).re := not_lt.mpr Real.goldenConj_neg.le
  have hl : log (1-(-(goldenConj:ℂ))) = 2*log (-goldenConj) := by
    rw [← small_root,sq,log_positive_mul small_positive small_positive,two_mul]
  have h := rogers_golden
  rw [rogers,hl] at h
  unfold plateauNumber core auxiliary centreLog
  rw [ite_eq_right hp,hl]
  linear_combination -2*h

theorem positive_plateau :
    plateauNumber goldenRatio = -9*(Real.pi:ℂ)^2/5 := by
  have hl : log (1+(goldenRatio:ℂ)) = 2*log goldenRatio := by
    rw [← large_root,sq,log_positive_mul large_positive large_positive,two_mul]
  have h := rogers_landen large_positive
  rw [large_ratio,rogers_golden,hl] at h
  unfold plateauNumber core auxiliary centreLog
  rw [ite_eq_left large_positive,sub_neg_eq_add,hl,negativeLog]
  linear_combination -2*h + 2*frequency_sq

end Frame

end Quench.Potts.Three.Spectral
end
