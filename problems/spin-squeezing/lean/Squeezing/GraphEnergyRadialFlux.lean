module

public import Squeezing.GraphEnergyRadialTest

@[expose] public section

/-!
# The antisymmetric part of the tested transition flux
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open Gaussian (step step_pos step_normal step_le)
open MeanField Sharp
variable {P : Mat N} {u v c m L : ℝ}
  {b : OrthonormalBasis ι ℂ (Space N)} {g q : ι → ℝ} {f d : ℝ → ℝ → ℝ}

def flux (p : ι → ι → ℝ) (g F : ι → ℝ) :=
  ∑ i, ∑ j, p i j * gap g i j * (1+tilt g i j) * (F j-F i)

def evenFlux (p : ι → ι → ℝ) (g D : ι → ℝ) :=
  ∑ i, ∑ j, p i j * gap g i j ^ 2 * (1-tilt g i j ^ 2) * D i

def defect (p x t a F D E : ℝ) :=
  p*x*(1+t)*(F-a*x*D) + a/2*(p*(1+t)*(t*x^2)*E)

theorem flux_error {p : ι → ι → ℝ} (h : Balance g p) (F D : ι → ℝ) (a : ℝ) :
    flux p g F - a * evenFlux p g D =
      ∑ i, ∑ j, defect (p i j) (gap g i j) (tilt g i j) a (F j-F i) (D i) (D i-D j) := by
  have he (x y z w : ℝ) : x*y*(1+z)*(a*y*w) = a*(x*y^2*(1+z)*w) := by ring
  simp only [defect,mul_sub (p _ _ * gap _ _ _ * _) _ (a*_*_),he,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,h.second_exchange,flux,evenFlux]
  ring

theorem defect_le {p x t a F D E : ℝ} (hp : 0 ≤ p) (ht : |t| ≤ 1)
    (ha : 0 ≤ a) (hF : |F-a*x*D| ≤ L*(a*x)^2) (hE : |E| ≤ L*a*|x|) :
    |defect p x t a F D E| ≤ 3*L*a^2 * (p*|x|^3) := by
  have hh : |1+t| ≤ 2 := by linarith only [abs_add_le (1:ℝ) t,abs_one (α:=ℝ),ht]
  rw [defect]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul,abs_of_nonneg hp,abs_of_nonneg (div_nonneg ha (by norm_num : (0:ℝ)≤2)),
    abs_of_nonneg (sq_nonneg x)]
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left hh (mul_nonneg hp (abs_nonneg x)))
    hF (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hh hp)
    (mul_le_mul_of_nonneg_right ht (sq_nonneg x)) (by positivity) (by positivity))
    hE (abs_nonneg _) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (div_nonneg ha (by norm_num : (0:ℝ) ≤ 2))
  refine (add_le_add h₁ h₃).trans_eq ?_
  rw [mul_pow a,←sq_abs x]
  ring

variable [Nonempty ι]

theorem tested_flux (h : Regular P 0) (hn : 0 < N) (hu : 0 < u) (hv : 0 ≤ v) (hj : v ≤ u)
    (he : ∀ i, coupling P u v (b i) = (g i:ℂ) • b i)
    (hq : ∀ i, jz N (b i) = (q i:ℂ) • b i) (hf : Test f d L) (m : ℝ) :
    |flux (transition b g) g (sample N u m g q f) -
      step N/u * evenFlux (transition b g) g (sample N u m g q d)| ≤
        3*L*thirdCost u / u^2 := by
  have hl := hf.nonneg
  have hs := step_pos hn
  rw [flux_error (reversible b g)]
  refine le_trans (b:=∑ i, ∑ j, 3*L*(step N/u)^2 *
      (transition b g i j * |gap g i j|^3)) ?_ ?_
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
    by_cases hr : transition b g i j = 0
    · simp [hr,defect]
    obtain ⟨h₁,h₂⟩ := sample_taylor hf hn hu hq hr m
    exact defect_le (transition_nn _ _ _ _) (tilt_le _ _ _) (by positivity) h₁ h₂
  simp only [←Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (third h hv hj he) (by positivity)).trans_eq ?_
  rw [div_pow]
  have hh := step_normal hn
  field_simp
  ring_nf at hh ⊢
  linear_combination L * thirdCost u * hh


end Squeezing.GraphEnergy.Radial
