module

public import Kpz.ThermalHierarchy.Orbit

/-!
# Curvature that survives a cancellation of the current overlap

Strict convexity alone does not imply a positive second derivative.
We combine the boost orbit with positivity of the Hessian to rule out
a zero along the successor of the Gibbs flow. This is the static part
of the lower bound for the second spatial moment.
-/

@[expose] public section
noncomputable section

open Filter Topology Set

namespace Kpz.ThermalHierarchy

namespace CutPotential

variable {M : Flows → ℝ} (p : CutPotential M)
include p

theorem hess_nonneg (x a : Flows) : 0 ≤ hess M x a a := by
  have hm : Monotone (fun t : ℝ => direction M (x + t • a) a) := by
    intro s t hst
    simp only [direction_shift]
    exact (p.line x a).monotoneOn_deriv (fun t _ => p.line_diff x a t)
      (mem_univ _) (mem_univ _) hst
  exact hm.deriv_nonneg

variable (R : Regular M)
include R

theorem hess_null {x d : Flows} (hd : hess M x d d = 0) (b : Flows) :
    hess M x b d = 0 := by
  let f (t : ℝ) := 2 * hess M x b d * t + hess M x b b * t^2
  have hmin : IsLocalMin f 0 := by
    refine Eventually.of_forall fun t => ?_
    change f 0 ≤ f t
    have h := p.hess_nonneg x (d + t • b)
    rw [R.hess_add,R.hess_scale,R.symm x _ d,R.hess_add,hd,R.hess_scale,R.symm x (d+t • b) b,
      R.hess_add,R.hess_scale,R.symm x d b] at h
    unfold f
    linarith
  have h : HasDerivAt f (2 * hess M x b d) 0 := by
    simpa [f] using (((hasDerivAt_id' (0:ℝ)).const_mul (2 * hess M x b d)).fun_add
      (((hasDerivAt_id' (0:ℝ)).pow 2).const_mul (hess M x b b)))
  linarith [h.deriv.symm.trans hmin.deriv_eq_zero]

variable (hb : ∀ y, direction M y (shift y) = 0)
include hb

/-- Formula us:eq:curvature for nonzero equilibrium parameters. -/
theorem shift_curvature {x : Flows} (hx : x ≠ 0) : 0 < hess M x (shift x) (shift x) := by
  apply (p.hess_nonneg _ _).lt_of_ne
  intro he
  obtain ⟨b,h⟩ := Orbit.no_stationary R hb p hx
  have hz := p.hess_null R he.symm b
  rw [R.boost_deriv hb,neg_eq_zero] at hz
  exact h hz

theorem flow_curvature {c : Flows} (hc : c ≠ 0) (β : ℝ) :
    0 < hess M (β • c) (shift c) (shift c) := by
  by_cases hβ : β = 0
  · rw [hβ,zero_smul,hess]
    simp only [zero_add,direction_ray]
    exact p.curvature _ (fun he => hc (shift_injective (he.trans (map_zero shift).symm)))
  have h := p.shift_curvature R hb (smul_ne_zero hβ hc)
  rw [map_smul,R.hess_scale,R.symm,R.hess_scale,← mul_assoc,← sq] at h
  exact pos_of_mul_pos_right h (sq_nonneg _)

/-- A spin-current response cannot be stationary along the successor
of the Gibbs flow, even where the signed Yangian overlap is zero. -/
theorem drift_slope {c : Flows} (hc : c ≠ 0) {u : Flows → ℝ} {C : ℝ} (hC : 0 < C)
    (h : ∀ x, direction M x (shift c) = -2/C * u x) (β : ℝ) :
    0 < -deriv (fun t : ℝ => u (β • c + t • shift c)) 0 := by
  have he : (fun t : ℝ => u (β • c + t • shift c)) =
      fun t => -(C/2) * direction M (β • c + t • shift c) (shift c) := by
    ext t
    rw [h]
    field_simp
  rw [he,((R.cross (β • c) (shift c) (shift c)).const_mul (-(C/2))).deriv,neg_mul,neg_neg]
  exact mul_pos (by positivity) (p.flow_curvature R hb hc β)

end CutPotential

end Kpz.ThermalHierarchy
