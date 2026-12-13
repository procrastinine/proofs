module

public import Quench.Thermal.ConeWeight
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Two scalings of the same thermal cone

Rescale space as r = uv. Near the origin the normalized integrand
approaches the beta density. Far from the origin it approaches a
constant, with an integrable bound uniform up to both edges.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Real
namespace Quench.Thermal

variable {x u v r t T κ b y : ℝ}


def coneShort (x u v : ℝ) := (2*(cosh u - cosh (u*v))/u^2)^(-x)
def coneLong (x u v : ℝ) :=
  ((1-exp (-(u*(1+v)))) * (1-exp (-(u*(1-v)))))^(-x)

theorem short_factor (u v : ℝ) :
    2*(cosh u - cosh (u*v))/u^2 =
      (2*sinh (u*(1+v)/2)/u) * (2*sinh (u*(1-v)/2)/u) := by
  let a := u*(1+v)/2
  let b := u*(1-v)/2
  have h₁ : cosh u = cosh a*cosh b + sinh a*sinh b := by
    rw [← cosh_add,show a+b=u by unfold a b;ring]
  have h₂ : cosh (u*v) = cosh a*cosh b - sinh a*sinh b := by
    rw [← cosh_sub,show a-b=u*v by unfold a b;ring]
  rw [h₁,h₂]
  unfold a b
  ring

theorem short_denom (hu : 0 < u) (hv : v ∈ Ioo (-1:ℝ) 1) :
    1-v^2 ≤ 2*(cosh u - cosh (u*v))/u^2 := by
  have h (z : ℝ) (hz : 0 ≤ z) : z ≤ 2*sinh (u*z/2)/u := by
    rw [le_div_iff₀ hu]
    linarith [self_le_sinh_iff.mpr (show 0 ≤ u*z/2 by positivity)]
  have hp : 0 ≤ 1+v := by linarith [hv.1]
  have hm : 0 ≤ 1-v := sub_nonneg.mpr hv.2.le
  rw [short_factor,show 1-v^2=(1+v)*(1-v) by ring]
  exact mul_le_mul (h _ hp) (h _ hm) hm (hp.trans (h _ hp))

theorem side_pos (hv : v ∈ Ioo (-1:ℝ) 1) : 0 < 1-v^2 := by
  nlinarith [mul_pos (sub_pos.mpr hv.1) (sub_pos.mpr hv.2)]

theorem short_pos (x : ℝ) (hu : 0 < u) (hv : v ∈ Ioo (-1:ℝ) 1) :
    0 < coneShort x u v :=
  rpow_pos_of_pos ((side_pos hv).trans_le (short_denom hu hv)) _

theorem short_bound (hx : 0 < x) (hu : 0 < u) (hv : v ∈ Ioo (-1:ℝ) 1) :
    coneShort x u v ≤ coneWeight x v :=
  rpow_le_rpow_of_nonpos (side_pos hv) (short_denom hu hv) (neg_nonpos.mpr hx.le)

theorem edge_limit (a : ℝ) :
    Tendsto (fun u : ℝ => 2*sinh (u*a/2)/u) (𝓝[>] 0) (𝓝 a) := by
  have h := ((((hasDerivAt_id' (0:ℝ)).mul_const a).div_const 2).sinh).const_mul 2
  have ht := hasDerivAt_iff_tendsto_slope.mp h
  simp only [slope_fun_def,vsub_eq_sub,zero_mul,zero_div,sinh_zero,sub_zero,
    smul_eq_mul,cosh_zero,one_mul,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ht
  refine (ht.mono_left (nhdsWithin_mono _ (show Ioi (0:ℝ) ⊆ {0}ᶜ from
    fun _ hv => ne_of_gt hv))).congr ?_
  intro y
  ring

theorem short_limit (x : ℝ) (hv : v ∈ Ioo (-1:ℝ) 1) :
    Tendsto (fun u : ℝ => coneShort x u v) (𝓝[>] 0) (𝓝 (coneWeight x v)) := by
  have ht := (edge_limit (1+v)).mul (edge_limit (1-v))
  rw [show (1+v)*(1-v)=1-v^2 by ring] at ht
  simpa only [coneShort,short_factor,coneWeight] using
    ht.rpow_const (p := -x) (.inl (side_pos hv).ne')

theorem long_factor (u v : ℝ) :
    2*(cosh u - cosh (u*v)) =
      exp u * ((1-exp (-(u*(1+v)))) * (1-exp (-(u*(1-v))))) := by
  rw [cosh_eq,cosh_eq]
  have h₁ : exp u * exp (-(u*(1+v))) = exp (-(u*v)) := by
    rw [← exp_add,show u+-(u*(1+v)) = -(u*v) by ring]
  have h₂ : exp u * exp (-(u*(1-v))) = exp (u*v) := by
    rw [← exp_add,show u+-(u*(1-v)) = u*v by ring]
  have h₃ : exp (-(u*v)) * exp (-(u*(1-v))) = exp (-u) := by
    rw [← exp_add,show -(u*v)+-(u*(1-v)) = -u by ring]
  rw [← mul_assoc (exp u),mul_sub (exp u) 1,mul_one,h₁,
    sub_mul,mul_sub (exp u),mul_sub (exp (-(u*v))),h₂,h₃]
  ring

theorem long_denom (hu : 0 < u) (hv : v ∈ Ioo (-1:ℝ) 1) :
    0 < (1-exp (-(u*(1+v)))) * (1-exp (-(u*(1-v)))) := by
  have h (z : ℝ) (hz : 0 < z) : 0 < 1-exp (-(u*z)) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hu hz)))
  exact mul_pos (h _ (by linarith [hv.1])) (h _ (sub_pos.mpr hv.2))

theorem long_pos (x : ℝ) (hu : 0 < u) (hv : v ∈ Ioo (-1:ℝ) 1) :
    0 < coneLong x u v := rpow_pos_of_pos (long_denom hu hv) _

theorem long_identity (x : ℝ) (hu : 0 < u) (hv : v ∈ Ioo (-1:ℝ) 1) :
    (2*(cosh u - cosh (u*v)))^(-x) = exp (-x*u) * coneLong x u v := by
  rw [long_factor,mul_rpow (exp_pos _).le (long_denom hu hv).le,
    rpow_def_of_pos (exp_pos _),log_exp,mul_comm u (-x)]
  rfl

theorem short_identity (x : ℝ) (hu : 0 < u) (hv : v ∈ Ioo (-1:ℝ) 1) :
    (2*(cosh u - cosh (u*v)))^(-x) = u^(-2*x) * coneShort x u v := by
  have hp := (side_pos hv).trans_le (short_denom hu hv)
  have he : 2*(cosh u - cosh (u*v)) = u^2 * (2*(cosh u - cosh (u*v))/u^2) :=
    (mul_div_cancel₀ _ (by positivity)).symm
  conv_lhs => rw [he,mul_rpow (sq_nonneg _) hp.le,← rpow_natCast_mul hu.le,
    show (↑(2:ℕ):ℝ)*-x = -2*x by norm_num]
  rfl

theorem long_bound (hx : 0 < x) (hu : 1 ≤ u) (hv : v ∈ Ioo (-1:ℝ) 1) :
    coneLong x u v ≤ exp x * coneWeight x v := by
  have h (z : ℝ) (hz : 0 < z) : 0 < 1-exp (-z) ∧ 1-exp (-z) ≤ 1-exp (-(u*z)) :=
    ⟨sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hz)),
      sub_le_sub_left (exp_le_exp.mpr (neg_le_neg (le_mul_of_one_le_left hz.le hu))) _⟩
  have h₁ := h (1+v) (by linarith [hv.1])
  have h₂ := h (1-v) (sub_pos.mpr hv.2)
  have he : coneLong x u v ≤ coneLong x 1 v := by
    simp only [coneLong,one_mul]
    exact rpow_le_rpow_of_nonpos (mul_pos h₁.1 h₂.1)
      (mul_le_mul h₁.2 h₂.2 h₂.1.le (h₁.1.le.trans h₁.2)) (neg_nonpos.mpr hx.le)
  have hh : coneShort x 1 v = exp (-x) * coneLong x 1 v := by
    simpa [coneShort] using long_identity x one_pos hv
  refine he.trans ?_
  have hh' := short_bound hx one_pos hv
  rw [hh,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at hh'
  exact hh'

theorem long_limit (x : ℝ) (hv : v ∈ Ioo (-1:ℝ) 1) :
    Tendsto (fun u : ℝ => coneLong x u v) atTop (𝓝 1) := by
  have h (z : ℝ) (hz : 0 < z) :
      Tendsto (fun u : ℝ => 1-exp (-(u*z))) atTop (𝓝 1) := by
    simpa only [sub_zero,Function.comp_def,id_eq] using tendsto_const_nhds.sub
      (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hz))
  have ht := (h (1+v) (by linarith [hv.1])).mul (h (1-v) (sub_pos.mpr hv.2))
  rw [one_mul] at ht
  simpa only [one_rpow,coneLong] using ht.rpow_const (p := -x) (.inl one_ne_zero)

end Quench.Thermal
end
