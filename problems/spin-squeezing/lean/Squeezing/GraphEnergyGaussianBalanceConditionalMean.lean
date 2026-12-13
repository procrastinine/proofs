module

public import Squeezing.GraphEnergyGaussianBalanceShiftedLimit

@[expose] public section

/-!
# Suppression of the conditional mean

For each outcome, apply Cauchy–Schwarz with the absolute difference
of the two charge laws as a weight. Its total mass is at most twice
the probability of that outcome, so the estimate remains useful after
conditioning even if some probabilities are small.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

open GibbsSymmetry RotationSpectrum.Radius

variable {N : ℕ} {w : Magnet N} {β a D : ℝ}
open Finset
variable {m : ℝ}
variable {X Y T : Op N}
variable {ι : Type} [Fintype ι] {f : w.Frame}


theorem mean_square_bound {α : Type} (u : Finset α) (p g q : α → ℝ) (v : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hg : ∀ i, 0 ≤ g i) (hv : 0 ≤ v)
    (h : ∑ i ∈ u, p i = v) (h' : ∑ i ∈ u, g i = v)
    (hq : ∑ i ∈ u, g i*q i = 0) :
    v*((∑ i ∈ u, p i*q i)/v)^2 ≤ 2*∑ i ∈ u, |p i-g i| * |q i|^2 := by
  let d := fun i => |p i-g i|
  have hd : ∑ i ∈ u, d i ≤ 2*v := by
    have hx (i : α) : d i ≤ p i+g i :=
      (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hp i),abs_of_nonneg (hg i)])
    apply (sum_le_sum (s:=u) fun i _ => hx i).trans_eq
    rw [sum_add_distrib,h,h',two_mul]
  have he : (∑ i ∈ u, (p i-g i)*q i)^2 ≤
      (∑ i ∈ u, d i) * ∑ i ∈ u, d i * |q i|^2 := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul u (fun i _ => abs_nonneg _)
      (fun i _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    intro i _
    unfold d
    rw [mul_pow,←mul_assoc,←sq,sq_abs,sq_abs]
  simp only [sub_mul,sum_sub_distrib,hq,sub_zero] at he
  rcases hv.eq_or_lt with h₀|h₀
  · rw [←h₀,zero_mul]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => by positivity)
  have hh := he.trans (mul_le_mul_of_nonneg_right hd
    (sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)))
  rw [div_pow,←mul_div_assoc,div_le_iff₀ (sq_pos_of_pos h₀)]
  linarith only [mul_le_mul_of_nonneg_left hh h₀.le]

namespace Resolution

variable (s : Resolution w ι)

theorem conditional_mean (hf : Lattice f) (β a : ℝ) :
    (∑ l, s.weight β l * s.conditional f β 1 l ^ 2) ≤
      2*s.weighted f β a 2 := by
  rw [weighted,mul_sum]
  refine sum_le_sum fun l _ => ?_
  simp only [conditional,pow_one]
  have hw := s.weight_nonneg hf β l
  apply mean_square_bound _ _ _ _ _ _ _ hw (s.sum_law hf _ _)
  · rw [←mul_sum,probability_sum,mul_one]
  · simp only [mul_assoc,←mul_sum]
    have hg := gaussian_first N (β*a)
    simp only [gaussianAverage,pow_one] at hg
    rw [hg,mul_zero]
  · intro i
    rw [s.law_eq]
    exact sq_nonneg _
  · exact fun i => mul_nonneg hw (probability_nonneg _ _ _)

end Resolution


end Squeezing.GraphEnergy.Gaussian.Balance
