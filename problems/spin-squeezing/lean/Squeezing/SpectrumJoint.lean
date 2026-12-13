module

public import Squeezing.SpectrumGaussian
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section

/-!
# The joint probability distribution of charge and energy step
-/

noncomputable section
namespace Squeezing.RotationSpectrum
open Filter
open scoped Topology


open MeasureTheory

theorem empirical_real {ι E : Type} [Fintype ι] [MeasurableSpace E]
    [MeasurableSingletonClass E] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (X : ι → E) (f : E → ℝ) :
    (∫ x, f x ∂(empirical p hp hs X : Measure E)) = ∑ i, p i*f (X i) := by
  change (∫ x, f x ∂(∑ i, ENNReal.ofReal (p i) • Measure.dirac (X i))) = _
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure,ENNReal.toReal_ofReal (hp i),integral_dirac,smul_eq_mul]
  · intro i _
    exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

def diag (x : ℝ) : ℝ × ℝ := (x,x)

namespace Law
variable (s : Law)

def point (i : s.Index) := (s.charge i,s.gap i)

theorem normalized (hp : 0 < s.mass) : ∑ i, s.weight i / s.mass = 1 := by
  rw [←Finset.sum_div,div_eq_iff hp.ne',one_mul]
  simp only [mass,avg,mul_one]

def origin : ProbabilityMeasure (ℝ × ℝ) := ⟨Measure.dirac (0,0),inferInstance⟩

/-- A zero transition mass is assigned the origin. This branch disappears
eventually under the concentration of the order radius. -/
def joint : ProbabilityMeasure (ℝ × ℝ) :=
  if hp : 0 < s.mass then
    empirical (fun i => s.weight i/s.mass) (fun i => div_nonneg (s.positive i) hp.le)
      (s.normalized hp) s.point
  else origin

theorem integral_joint (hp : 0 < s.mass) (f : ℝ × ℝ → ℝ) :
    (∫ x, f x ∂(s.joint : Measure (ℝ × ℝ))) = s.avg (fun i => f (s.point i)) / s.mass := by
  rw [joint,dite_eq_left hp,empirical_real,avg,Finset.sum_div]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem cauchy (f : s.Index → ℝ) :
    (s.avg f)^2 ≤ s.mass * s.avg (fun i => f i ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset s.Index)
    (fun i => Real.sqrt (s.weight i)) (fun i => Real.sqrt (s.weight i)*f i)
  simp only [←mul_assoc,←sq,mul_pow,Real.sq_sqrt (s.positive _)] at h
  simpa only [avg,mass,mul_one] using h

theorem reduce_lipschitz (f : ℝ × ℝ → ℝ) {C L : ℝ}
    (hC : ∀ x y, |f x - f y| ≤ C)
    (hL : ∀ x y, |f x - f y| ≤ L*dist x y) :
    |s.avg (fun i => f (s.point i)) - s.avg (fun i => f (diag (s.charge i)))| ≤
       Real.sqrt (s.mass * ((C^2+L^2)*s.error)) := by
  let F (i : s.Index) := f (s.point i) - f (diag (s.charge i))
  have hsq (i : s.Index) : F i ^ 2 ≤ (C^2+L^2)*loss (s.gap i-s.charge i) := by
    rw [loss]
    rcases le_total 1 ((s.gap i-s.charge i)^2) with h|h
    · rw [min_eq_left h,mul_one]
      have hh := pow_le_pow_left₀ (abs_nonneg _) (hC (s.point i) (diag (s.charge i))) 2
      rw [sq_abs] at hh
      exact hh.trans (le_add_of_nonneg_right (sq_nonneg _))
    rw [min_eq_right h]
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hL (s.point i) (diag (s.charge i))) 2
    rw [sq_abs,mul_pow,Prod.dist_eq] at hh
    simp only [point,diag,dist_self,max_eq_right (abs_nonneg (s.gap i-s.charge i)),Real.dist_eq,sq_abs] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
      (sq_nonneg _)) (sq_nonneg _))
  have hp : 0 ≤ s.mass := s.avg_nonneg (fun _ => zero_le_one)
  have he : s.avg (fun i => F i ^ 2) ≤ (C^2+L^2)*s.error := by
    rw [error,←avg_mul]
    exact s.avg_mono hsq
  have hh := (s.cauchy F).trans (mul_le_mul_of_nonneg_left he hp)
  have hu := Real.sqrt_le_sqrt hh
  rw [Real.sqrt_sq_eq_abs] at hu
  simpa only [F,avg,mul_sub,Finset.sum_sub_distrib] using hu

end Law

namespace Gibbs
variable {r ε : ℝ} (g : Gibbs r ε)

theorem marginal {f : ℝ → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C) :
    |g.law.avg (fun i => f (g.law.charge i)) - r*g.mean f| ≤ r*C*g.defect := by
  rw [g.charge_avg,mean,defect,Finset.mul_sum,←Finset.sum_sub_distrib,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  have hp := mul_nonneg g.scale.le (g.prob i)
  rw [show r*g.p i*g.row i*f (g.q i)-r*(g.p i*f (g.q i)) =
    r*g.p i*f (g.q i)*(g.row i-1) by ring,abs_mul,abs_mul,abs_of_nonneg hp]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hf _) hp)
    (abs_nonneg (g.row i-1))).trans_eq
  ring

end Gibbs

end Squeezing.RotationSpectrum
