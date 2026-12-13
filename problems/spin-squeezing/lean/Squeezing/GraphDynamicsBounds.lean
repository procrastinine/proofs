module

public import Squeezing.GraphDynamicsModel

@[expose] public section

/-!
# Form and torque bounds from the nonuniform graph eigenvalues
-/

noncomputable section
namespace Squeezing.GraphDynamics
open ChainOperators GraphSpin GuardHilbert HybridCasimir
open scoped InnerProductSpace

variable {N l k : ℕ}

open GraphEnergy QuarticThermal CollectiveTraces Conjecture
variable {p : Parameters} {K : Op N} {x z : Mat N}

namespace Admissible

variable (h : Admissible p K x z)
include h

theorem coercive : Coercive (generator K p.J x z) ⌊p.radius*N⌋₊ (cost x x z)
    p.slope p.slack := by
  intro v hv
  have hi := GraphEnergy.upper h.size p.cap_pos h.xy h.xy h.axial v
  have hl := mul_le_mul_of_nonneg_left (deficit_lower h.size p.radius_pos.le hv)
    p.gap_pos.le
  have he : p.slope * expval (loss N) v =
      ((p.δ/2)*(1-p.radius)-p.κ) * expval (loss N) v := by rw [p.slope_eq]
  rw [shifted_form,generator_form,Parameters.slack]
  linarith only [h.exchange.lower v,hi,hl,he]

theorem perturbation (v : Space N) :
    p.B * expval (deficit N) v + penalty p.B * cost x x z * ‖v‖^2 ≤
      p.torqueScale * expval (shifted N (cost x x z)) v := by
  rw [shifted_form,Parameters.torqueScale]
  linarith only [mul_le_mul_of_nonneg_left (deficit_le h.size v) p.bound.le,
    mul_nonneg (penalty_pos p.B).le (form_loss_nonneg v),
    mul_nonneg p.bound.le (mul_nonneg (cost_pos x x z).le (sq_nonneg ‖v‖))]

theorem field (v : Space N) :
    |expval (V x x z) v| ≤ p.torqueScale * expval (shifted N (cost x x z)) v :=
  (GraphEnergy.absolute h.size p.bound h.xyNorm h.xyNorm h.axialNorm v).trans (h.perturbation v)

theorem controlled : Controlled (generator K p.J x z) (cost x x z) p.formScale := by
  refine ⟨cost_one _ _ _,p.form_pos.le,generator_symm h.exchange.rotation _ _ _,
    generator_band h.exchange.rotation _ _ _,?_⟩
  intro v
  have hl : 0 ≤ expval (loss N) v := form_loss_nonneg v
  have hr : 0 ≤ cost x x z * ‖v‖^2 := mul_nonneg (cost_pos _ _ _).le (sq_nonneg _)
  have hp := h.field v
  rw [shifted_form] at hp
  have hm := (abs_le.mp hp)
  have h₁ := mul_le_mul_of_nonneg_left (deficit_le h.size v) p.J_pos.le
  have h₂ := mul_nonneg p.J_pos.le (deficit_pos h.size v)
  have hc := mul_nonneg (add_nonneg (add_nonneg p.positive p.negative) p.J_pos.le) hr
  have ht := mul_nonneg p.torque_pos.le (add_nonneg hl hr)
  rw [generator_form,Parameters.formScale,shifted_form,abs_le]
  constructor
  · linarith only [hm.2,h.exchange.lower v,h₂,hc,ht,mul_nonneg p.positive hl,
      mul_nonneg p.J_pos.le hl]
  linarith only [hm.1,h.exchange.upper v,h₁,hc,ht,mul_nonneg p.negative hl,
    mul_nonneg p.J_pos.le hl]

omit h in
theorem torque_generator {D : Op N} (hd : Commute (casimir N) D)
    (hk : Commute K D) (J : ℝ) (x z : Mat N) :
    torque D (generator K J x z) = ((-(1/2):ℝ):ℂ) • torque D (V x x z) := by
  have he := hk.symm.add_right (commute_scale (deficit_commute hd) ((J/2:ℝ):ℂ))
  change Complex.I • (D * generator K J x z - generator K J x z * D) =
    ((-(1/2):ℝ):ℂ) • (Complex.I • (D * V x x z - V x x z * D))
  rw [generator,mul_sub,sub_mul,he.eq,
    GibbsSymmetry.mul_scalar,GibbsSymmetry.scalar_mul,
    Complex.ofReal_neg]
  module

theorem torque_controlled {D : Op N} (hd : Commute (casimir N) D)
    (hk : Commute K D) (hs : D.toLinearMap.IsSymmetric)
    (hb : ∀ v, |expval (torque D (V x x z)) v| ≤
      2*(p.B * expval (deficit N) v + penalty p.B * cost x x z * ‖v‖^2)) :
    Controlled (torque D (generator K p.J x z)) (cost x x z) p.torqueScale := by
  refine ⟨cost_one _ _ _,p.torque_pos.le,torque_symmetric hs h.controlled.symm,
    torque_band hd h.controlled.band,?_⟩
  intro v
  rw [torque_generator hd hk,expval_rsmul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  linarith only [hb v,h.perturbation v]

theorem torque_x :
    Controlled (torque (jx N) (generator K p.J x z)) (cost x x z) p.torqueScale :=
  h.torque_controlled (spin_invariant N).1 h.exchange.rotation.x jx_symmetric
    (absolute_x h.size p.bound h.xyNorm h.xyNorm h.axialNorm)

theorem torque_y :
    Controlled (torque (jy N) (generator K p.J x z)) (cost x x z) p.torqueScale :=
  h.torque_controlled (spin_invariant N).2.1 h.exchange.rotation.y
    (GraphCost.conjugate_symmetric _) (absolute_y h.size p.bound h.xyNorm h.xyNorm h.axialNorm)

end Admissible

end Squeezing.GraphDynamics
