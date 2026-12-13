module

public import Quench.Thermal.Pair

/-!
# Beta function of a thermal delay

For 0 < x < 1 the law with density proportional to
(2 sinh(y/2))^(−x) on y > 0 is a probability distribution. Evaluating
its complex Laplace transform gives every temperature-scaled harmonic
at once, including the normalization at zero mode and zero frequency.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped ENNReal

namespace Quench.Thermal

def shape (x y : ℝ) := (2 * Real.sinh (y/2)) ^ (-x)

def mass (x : ℝ) := Real.Gamma (x/2) * Real.Gamma (1-x) / Real.Gamma (x/2 + (1-x))

def beta (x κ : ℝ) (m : ℕ) := betaIntegral (((x:ℂ) + m + κ*I)/2) (↑(1-x))

def density (x y : ℝ) := ENNReal.ofReal (shape x y / mass x)

def law (x : ℝ) := (volume.restrict (Ioi (0:ℝ))).withDensity (density x)

def profile (x : ℝ) := pairTrace (law x)

variable {x y : ℝ}

theorem mass_pos (hx : 0 < x) (hx' : x < 1) : 0 < mass x :=
  div_pos (mul_pos (Real.Gamma_pos_of_pos (half_pos hx)) (Real.Gamma_pos_of_pos (sub_pos.mpr hx')))
    (Real.Gamma_pos_of_pos (add_pos (half_pos hx) (sub_pos.mpr hx')))

theorem beta_zero (hx : 0 < x) (hx' : x < 1) : beta x 0 0 = (mass x : ℂ) := by
  rw [beta,show ((x:ℂ) + (0:ℕ) + ↑(0:ℝ)*I)/2 = ↑(x/2) by push_cast;ring,
    betaIntegral_eq_Gamma_mul_div _ _ (show 0 < (↑(x/2):ℂ).re from half_pos hx)
      (show 0 < (↑(1-x):ℂ).re from sub_pos.mpr hx'),
    ← ofReal_add,Gamma_ofReal,Gamma_ofReal,Gamma_ofReal,mass,ofReal_div,ofReal_mul]

theorem shape_pos (x : ℝ) (hy : 0 < y) : 0 < shape x y :=
  Real.rpow_pos_of_pos (mul_pos zero_lt_two (Real.sinh_pos_iff.mpr (half_pos hy))) _

theorem shape_eq (x : ℝ) (hy : 0 < y) :
    shape x y = Real.exp (-(x*y/2)) * (1 - Real.exp (-y)) ^ (-x) := by
  have h : 0 < 1 - Real.exp (-y) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy))
  have hs : 2 * Real.sinh (y/2) = Real.exp (y/2) * (1 - Real.exp (-y)) := by
    rw [Real.sinh_eq,mul_sub,mul_one,← Real.exp_add,show y/2 + -y = -(y/2) by ring]
    ring
  rw [shape,hs,Real.mul_rpow (Real.exp_pos _).le h.le,
    Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,show y/2 * -x = -(x*y/2) by ring]

private theorem exp_image :
    (fun y : ℝ => Real.exp (-y)) '' (Ioi (0:ℝ)) = Ioo (0:ℝ) 1 := by
  ext t
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy)⟩
  · intro ht
    exact ⟨-Real.log t,neg_pos.mpr (Real.log_neg ht.1 ht.2),by simp [Real.exp_log ht.1]⟩

private theorem exp_factor (x κ : ℝ) (m : ℕ) (hy : 0 < y) :
    (Real.exp (-y) : ℂ) * ((Real.exp (-y) : ℂ) ^ (((x:ℂ) + m + κ*I)/2 - 1) *
        (1 - (Real.exp (-y) : ℂ)) ^ ((↑(1-x):ℂ) - 1)) =
      (shape x y : ℂ) * damping κ m y := by
  have he := Real.exp_pos (-y)
  have h : 0 < 1 - Real.exp (-y) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy))
  rw [shape_eq x hy,ofReal_mul,ofReal_cpow h.le,ofReal_sub (1:ℝ) (Real.exp (-y)),ofReal_one,
    show (↑(1-x):ℂ) - 1 = ↑(-x) by push_cast;ring,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr he.ne'),← ofReal_log he.le,Real.log_exp,
    ← mul_assoc,damping,mul_right_comm (↑(Real.exp (-(x*y/2))) : ℂ)]
  rw [ofReal_exp,ofReal_exp,← Complex.exp_add,← Complex.exp_add]
  push_cast
  ring_nf

theorem shape_transform (x κ : ℝ) (m : ℕ) :
    (∫ y in Ioi (0:ℝ), (shape x y : ℂ) * damping κ m y) = beta x κ m := by
  have hd (y : ℝ) (_ : y ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-y)) (Ioi (0:ℝ)) y := by
    simpa using (hasDerivAt_id' y).neg.exp.hasDerivWithinAt (s := Ioi 0)
  have hi : InjOn (fun y : ℝ => Real.exp (-y)) (Ioi 0) :=
    fun _ _ _ _ h => neg_injective (Real.exp_injective h)
  rw [beta,betaIntegral,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
    ← exp_image,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only
  rw [abs_neg,abs_of_pos (Real.exp_pos _),Complex.real_smul]
  exact (exp_factor x κ m hy).symm

theorem density_measurable (x : ℝ) : Measurable (density x) := by
  unfold density shape
  fun_prop

theorem law_positive (x : ℝ) : ∀ᵐ y ∂law x, 0 < y :=
  ae_iff.mpr ((withDensity_absolutelyContinuous _ _) (ae_iff.mp (ae_restrict_mem measurableSet_Ioi)))

instance law_nullSingleton (x : ℝ) : NullSingletonClass (law x) := by
  constructor
  intro y
  exact (withDensity_absolutelyContinuous _ _) (measure_singleton y)

theorem transform_law (hx : 0 < x) (hx' : x < 1) (κ : ℝ) (m : ℕ) :
    transform (law x) κ m = beta x κ m / (mass x : ℂ) := by
  rw [transform,law,integral_withDensity_eq_integral_toReal_smul (density_measurable _)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),← shape_transform,← integral_div]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only
  rw [density,ENNReal.toReal_ofReal (div_pos (shape_pos x hy) (mass_pos hx hx')).le,
    Complex.real_smul,ofReal_div,div_mul_eq_mul_div]

theorem law_probability (hx : 0 < x) (hx' : x < 1) : IsProbabilityMeasure (law x) := by
  have hm : (mass x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (mass_pos hx hx').ne'
  have h := transform_law hx hx' 0 0
  rw [beta_zero hx hx',div_self hm] at h
  simp [transform,damping,integral_const] at h
  constructor
  have hr : (law x Set.univ).toReal = 1 := h
  have hn : law x Set.univ ≠ ∞ := by
    intro hn
    simp [hn] at hr
  rw [← ENNReal.ofReal_toReal hn,hr,ENNReal.ofReal_one]

end Quench.Thermal
end
