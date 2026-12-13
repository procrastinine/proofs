module

public import Mbl.Counting.BlockAngles

/-!
# Characteristic function of a standardized charge

At infinite temperature the first measurement of a block charge has
a product law across sites. The same is true for the final measurement.
We allow unequal probabilities for the one-site values, so spectral
degeneracies do not require additional notation.
-/

@[expose] public section

noncomputable section

namespace Mbl.Counting

open Finset
open scoped BigOperators

namespace Block

/-- A finite one-site distribution centered and scaled to variance one. -/
structure Site (S : Type*) [Fintype S] where
  value : S → ℝ
  prob : S → ℝ
  nonneg : ∀ i, 0 ≤ prob i
  total : ∑ i, prob i = 1
  centered : ∑ i, prob i * value i = 0
  variance : ∑ i, prob i * value i ^ 2 = 1

namespace Site

variable {S : Type*} [Fintype S] (s : Site S)

/-- Expectation of a function of the sum of n independent site values. -/
def mean (n : ℕ) (f : ℝ → ℝ) :=
  ∑ x : Fin n → S, (∏ i, s.prob (x i)) * f (∑ i, s.value (x i))

/-- The one-site characteristic function. -/
def phi (θ : ℝ) :=
  ∑ i, (s.prob i : ℂ) * Complex.exp ((θ * s.value i : ℝ) * Complex.I)

/-- A fixed positive angular scale for the small-frequency estimate. -/
def radius := min (1/4 : ℝ) (1 + 2 * ∑ i, |s.value i|)⁻¹

theorem radius_pos : 0 < s.radius := by unfold radius; positivity

theorem radius_le : s.radius ≤ 1/4 := min_le_left _ _

private theorem small {θ : ℝ} (hθ : |θ| ≤ s.radius) (i j : S) :
    |θ * (s.value i - s.value j)| ≤ 1 := by
  have hb (k : S) : |s.value k| ≤ ∑ l, |s.value l| :=
    single_le_sum (fun l _ => abs_nonneg (s.value l)) (mem_univ k)
  have ht : |s.value i-s.value j| ≤ 1 + 2 * ∑ l, |s.value l| :=
    (abs_sub _ _).trans (by linarith [hb i,hb j])
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans ?_
  have he := hθ.trans (min_le_right _ _)
  rw [← one_div] at he
  exact (le_div_iff₀ (by positivity : 0 < 1 + 2 * ∑ i, |s.value i|)).mp he

private theorem quadratic {x : ℝ} (hx : |x| ≤ 1) :
    Real.cos x ≤ 1 - x^2/4 := by
  have h := (abs_le.mp (Real.cos_bound hx)).2
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [one_pow] at hsq
  have h4 := mul_le_mul_of_nonneg_right hsq (sq_nonneg |x|)
  rw [← pow_add,one_mul,sq_abs] at h4
  norm_num at h4
  linarith [sq_nonneg x]

private theorem shifted (x : ℝ) : ∑ j, s.prob j * (x - s.value j)^2 = x^2 + 1 := by
  calc
    _ = ∑ j, (x^2*s.prob j - (2*x)*(s.prob j*s.value j) +
        s.prob j * s.value j ^ 2) := by
      refine sum_congr rfl fun j _ => ?_
      ring
    _ = _ := by rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,
      s.total,s.centered,s.variance]; ring

private theorem pair_variance :
    ∑ i, s.prob i * ∑ j, s.prob j * (s.value i - s.value j)^2 = 2 := by
  simp_rw [s.shifted,mul_add,mul_one]
  rw [sum_add_distrib,s.variance,s.total]
  norm_num

theorem phi_pair (θ : ℝ) : Complex.normSq (s.phi θ) =
    ∑ i, s.prob i * ∑ j, s.prob j * Real.cos (θ * (s.value i-s.value j)) := by
  simp only [Complex.normSq_apply,phi,Complex.re_sum,Complex.im_sum,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,zero_mul,sub_zero,add_zero,
    mul_sub,Real.cos_sub]
  rw [sum_mul_sum,sum_mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

/-- Unit variance makes the squared modulus decay at least as fast as
exp(−θ²/2) throughout a neighborhood depending only on the charge. -/
theorem phi_bound {θ : ℝ} (hθ : |θ| ≤ s.radius) :
    Complex.normSq (s.phi θ) ≤ Real.exp (-(θ^2)/2) := by
  rw [s.phi_pair]
  calc
    _ ≤ ∑ i, s.prob i * ∑ j, (s.prob j -
        θ^2/4 * (s.prob j * (s.value i-s.value j)^2)) := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (sum_le_sum fun j _ => ?_) (s.nonneg i)
      exact (mul_le_mul_of_nonneg_left (quadratic (s.small hθ i j)) (s.nonneg j)).trans_eq
        (by ring)
    _ = -(θ^2)/2 + 1 := by
      simp_rw [sum_sub_distrib,← mul_sum,s.total,mul_sub,mul_one]
      have he (i : S) (z : ℝ) : s.prob i * (θ^2/4 * z) = θ^2/4 * (s.prob i*z) := by ring
      simp_rw [he]
      rw [sum_sub_distrib,s.total,← mul_sum,s.pair_variance]
      ring
    _ ≤ _ := Real.add_one_le_exp _

/-- Factor the characteristic function of the full product distribution. -/
theorem product (n : ℕ) (θ : ℝ) :
    ∑ x : Fin n → S, ((∏ i, s.prob (x i) : ℝ) : ℂ) *
      Complex.exp ((θ * ∑ i, s.value (x i) : ℝ) * Complex.I) = s.phi θ ^ n := by
  have h := Fintype.prod_sum (κ := fun _ : Fin n => S)
    (fun _ i => (s.prob i : ℂ) * Complex.exp ((θ * s.value i : ℝ) * Complex.I))
  rw [prod_const,card_univ,Fintype.card_fin] at h
  unfold phi
  rw [h]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib,Complex.ofReal_prod,mul_sum,Complex.ofReal_sum,sum_mul,Complex.exp_sum]

/-- The independent contribution for an n-site block is precisely the
nth power of the one-site squared modulus. -/
theorem mean_sq (n : ℕ) (θ : ℝ) :
    (s.mean n (fun x => Real.cos (θ*x)))^2 + (s.mean n (fun x => Real.sin (θ*x)))^2 =
      Complex.normSq (s.phi θ)^n := by
  rw [← map_pow,← s.product,Complex.normSq_apply]
  simp only [mean,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
    zero_mul,sub_zero,add_zero,sq]

theorem mean_bound (n : ℕ) {θ : ℝ} (hθ : |θ| ≤ s.radius) :
    (s.mean n (fun x => Real.cos (θ*x)))^2 + (s.mean n (fun x => Real.sin (θ*x)))^2 ≤
      Real.exp (-(n : ℝ)*θ^2/2) := by
  rw [s.mean_sq]
  refine (pow_le_pow_left₀ (Complex.normSq_nonneg _) (s.phi_bound hθ) n).trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  ring

end Site
end Block

end Mbl.Counting
