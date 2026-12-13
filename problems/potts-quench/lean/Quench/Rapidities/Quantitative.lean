module

public import Quench.Rapidities.Primitive

/-!
# An inverse-length bound for smooth tests
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

/-- The nonlinear remainder in the derivative of the counting phase. -/
def remainder (R D : ℝ → ℝ) (x : ℝ) := ∫ y, deriv R (x-y) * D y

theorem Filled.slope (h : Filled ξ K R u z c) (x : ℝ) :
    deriv z x = 2*(n:ℝ)*density x + remainder R (discrepancy u z) x :=
  h.dressed x

theorem norm_product {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) :
    ‖a*b‖ ≤ A * B := by
  rw [norm_mul]
  exact mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)

theorem norm_product_one {A : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ 1) :
    ‖a*b‖ ≤ A := by simpa using norm_product ha hb

namespace CriticalKernel

variable (g : CriticalKernel ξ K R m) (h : Filled ξ K R u z c)

include g h

theorem remainder_integrable : Integrable (remainder R (discrepancy u z)) := by
  refine ((g.phase_integrable h).sub (density_integrable.const_mul (2*(n:ℝ)))).congr ?_
  exact .of_forall fun x => by simp only [Pi.sub_apply,h.slope];ring

theorem remainder_bound (hc : |c| ≤ 1/2) (x : ℝ) :
    ‖remainder R (discrepancy u z) x‖ ≤ ∫ s, ‖deriv R s‖ := by
  have hd := g.derivative.comp_sub_left x
  have hi := hd.mul_bdd h.measurable_D.aestronglyMeasurable (.of_forall (h.bound_D hc))
  rw [← integral_sub_left_eq_self (fun s => ‖deriv R s‖) volume x]
  exact (norm_integral_le_integral_norm _).trans (integral_mono hi.norm hd.norm
    (fun y => norm_product_one le_rfl (h.bound_D hc y)))

end CriticalKernel

namespace Centred
variable {P p f f' : ℝ → ℝ} (hp : Centred P p) (g : CriticalKernel ξ K R m)
  (h : Filled ξ K R u z c)

include hp g h

theorem split (hab : a ≤ b) (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f') :
    (2*(n:ℝ)) * (∫ x in a..b, f x * density x * p (deviation u z c x)) =
      f b * P (deviation u z c b) - f a * P (deviation u z c a) -
      (∫ x in a..b, f' x * P (deviation u z c x)) -
      (∫ x in a..b, f x * (remainder R (discrepancy u z) x * p (deviation u z c x))) := by
  have ht := hp.parts h g hab hf hf'
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hr := (hp.integral h (g.remainder_integrable h)).intervalIntegrable.continuousOn_mul
    hc.continuousOn (a := a) (b := b)
  have hi := ((hp.integral h density_integrable).intervalIntegrable.continuousOn_mul
    hc.continuousOn (a := a) (b := b)).const_mul (2*(n:ℝ))
  have he (x : ℝ) : f x * (deriv z x * p (deviation u z c x)) =
      2*(n:ℝ)*(f x * (density x * p (deviation u z c x))) +
      f x * (remainder R (discrepancy u z) x * p (deviation u z c x)) := by
    rw [h.slope];ring
  simp_rw [he] at ht
  rw [intervalIntegral.integral_add hi hr,intervalIntegral.integral_const_mul] at ht
  simp_rw [mul_assoc (f _) (density _)]
  linarith

/-- No estimate on the derivative of the inverse phase is required here.
Each full jump cancels because the primitive has equal boundary values. -/
theorem quantitative (hc : |c| ≤ 1/2) (hab : a ≤ b)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f') {A B : ℝ}
    (hA : ∀ x ∈ Set.Icc a b, ‖f x‖ ≤ A) (hB : ∀ x ∈ Set.Icc a b, ‖f' x‖ ≤ B) :
    (2*(n:ℝ)) * ‖∫ x in a..b, f x * density x * p (deviation u z c x)‖ ≤
      A+A + B*|b-a| + A*(∫ s, ‖deriv R s‖)*|b-a| := by
  have hi : Set.uIoc a b ⊆ Set.Icc a b := by
    rw [uIoc_of_le hab]
    exact Set.Ioc_subset_Icc_self
  rw [← Real.norm_of_nonneg (show 0 ≤ 2*(n:ℝ) by positivity),← norm_mul,hp.split g h hab hf hf']
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
  · exact norm_product_one (hA b (Set.right_mem_Icc.mpr hab)) (hp.primitive _ (h.bound _))
  · exact norm_product_one (hA a (Set.left_mem_Icc.mpr hab)) (hp.primitive _ (h.bound _))
  · exact intervalIntegral.norm_integral_le_of_norm_le_const fun x hx =>
      norm_product_one (hB x (hi hx)) (hp.primitive _ (h.bound _))
  · exact intervalIntegral.norm_integral_le_of_norm_le_const fun x hx =>
      norm_product (hA x (hi hx)) (norm_product_one (g.remainder_bound h hc _) (hp.norm h _))

end Centred

end Quench.Bethe
end
