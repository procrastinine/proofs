module

public import Quench.Protocol.Gaps
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# An exponential tilt for short gaps

For each mark use a factor from each adjacent gap. In the product
every gap occurs twice. The resulting one-variable density is
integrable for moment exponent strictly below a half. The same
inequality works for any pairing of the two copies of the gap list.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open MeasureTheory

variable {a b x y : ℝ}

def singular (b t : ℝ) := 1 + (t ^ (-b))^2

def edge (b t : ℝ) := Real.sqrt (singular b t)

theorem singular_nonneg (b t : ℝ) : 0 ≤ singular b t := by unfold singular; positivity

theorem edge_sq (b t : ℝ) : edge b t ^ 2 = singular b t :=
  Real.sq_sqrt (singular_nonneg _ _)

theorem edge_ge_one (b t : ℝ) : 1 ≤ edge b t :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))

theorem edge_ge_power (b t : ℝ) : t ^ (-b) ≤ edge b t :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)

theorem edge_bound (ha : 0 < a) (hx : 0 < x) (b : ℝ) :
    x ^ (-b) ≤ a ^ b * edge b (a*x) := by
  have he : x ^ (-b) = a ^ b * (a*x) ^ (-b) := by
    rw [Real.mul_rpow ha.le hx.le,← mul_assoc,← Real.rpow_add ha,add_neg_cancel,
      Real.rpow_zero,one_mul]
  exact he.trans_le (mul_le_mul_of_nonneg_left (edge_ge_power _ _) (Real.rpow_nonneg ha.le _))

theorem min_bound (ha : 0 < a) (hx : 0 < x) (hy : 0 < y) (b : ℝ) :
    (min x y) ^ (-b) ≤ a ^ b * (edge b (a*x) * edge b (a*y)) := by
  have hp := Real.rpow_nonneg ha.le b
  rcases le_total x y with h|h
  · rw [min_eq_left h]
    exact (edge_bound ha hx b).trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (Real.sqrt_nonneg _) (edge_ge_one _ _)) hp)
  rw [min_eq_right h,mul_comm (edge _ _)]
  exact (edge_bound ha hy b).trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (Real.sqrt_nonneg _) (edge_ge_one _ _)) hp)

theorem paired_bound {J : Type*} [Fintype J] {u : J → ℝ} (τ : Equiv.Perm J)
    (ha : 0 < a) (hu : ∀ j, 0 < u j) (b : ℝ) :
    (∏ j, (min (u j) (u (τ j))) ^ (-b)) ≤
      (a^b)^Fintype.card J * ∏ j, singular b (a*u j) := by
  apply (Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ =>
    Real.rpow_nonneg (lt_min (hu _) (hu _)).le _) (fun j _ =>
      min_bound ha (hu j) (hu (τ j)) b)).trans
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Finset.prod_mul_distrib,
    Equiv.prod_comp τ (fun j => edge b (a*u j)),← sq,← Finset.prod_pow]
  simp only [edge_sq,le_refl]

def density (b : ℝ) := (Ioi (0:ℝ)).indicator (fun t => Real.exp (-t) * singular b t)

def normalizer (b : ℝ) := 1 + Real.Gamma (1-2*b)

theorem normalizer_pos (hb : b < 1/2) : 0 < normalizer b :=
  add_pos one_pos (Real.Gamma_pos_of_pos (by linarith))

theorem density_nonneg (b t : ℝ) : 0 ≤ density b t :=
  indicator_nonneg (fun _ _ => mul_nonneg (Real.exp_pos _).le (singular_nonneg _ _)) _

theorem density_formula (b : ℝ) :
    density b = (Ioi (0:ℝ)).indicator (fun t => Real.exp (-t) * t ^ ((1:ℝ)-1) +
      Real.exp (-t) * t ^ (1-2*b-1)) := by
  ext t
  by_cases ht : 0 < t
  · rw [density,indicator_of_mem (mem_Ioi.mpr ht),indicator_of_mem (mem_Ioi.mpr ht),
      singular,show 1-2*b-1 = (-b)*(↑(2:ℕ):ℝ) by push_cast; ring,
      Real.rpow_mul_natCast ht.le]
    simp [mul_add]
  simp [density,ht]

theorem density_integrable (hb : b < 1/2) : Integrable (density b) := by
  rw [density_formula,integrable_indicator_iff measurableSet_Ioi]
  exact (Real.GammaIntegral_convergent one_pos).add
    (Real.GammaIntegral_convergent (by linarith))

theorem density_integral (hb : b < 1/2) : (∫ t, density b t) = normalizer b := by
  have hp : 0 < 1-2*b := by linarith
  rw [density_formula,integral_indicator measurableSet_Ioi,
    integral_add (Real.GammaIntegral_convergent one_pos) (Real.GammaIntegral_convergent hp),
    ← Real.Gamma_eq_integral one_pos,← Real.Gamma_eq_integral hp,Real.Gamma_one]
  rfl

def tilted (a b t : ℝ) := a^b * density b (a*t)

theorem tilted_integrable (ha : 0 < a) (hb : b < 1/2) : Integrable (tilted a b) :=
  ((integrable_comp_mul_left_iff (density b) ha.ne').mpr (density_integrable hb)).const_mul _

theorem tilted_integral (ha : 0 < a) (hb : b < 1/2) :
    (∫ t, tilted a b t) = a ^ (b-1) * normalizer b := by
  unfold tilted
  rw [integral_const_mul,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr ha),
    density_integral hb,smul_eq_mul,Real.rpow_sub ha,Real.rpow_one,div_eq_mul_inv,mul_assoc]

end Quench.Protocol
end
