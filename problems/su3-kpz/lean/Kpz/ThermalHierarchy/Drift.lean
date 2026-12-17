import Kpz.ThermalHierarchy.Curvature
import Kpz.ThermalHierarchy.Static
import Kpz.ThermalHierarchy.Speed

/-!
# Deriving the velocity criterion from a boost and a propagation cone

A flow is a finite linear combination of the commuting local charges.
The response of its spin current to a field is linear in the coefficients
of the flow. The boost produces the next such response by differentiation.
This suffices to recover the whole gradient of the cut covariance. To
bound the velocities uniformly over states, each state may have its own
equilibrium Hilbert space and its own estimate outside the same cone.
-/

noncomputable section

open Filter Topology Set Kpz.ThermalTransport

namespace Kpz.ThermalHierarchy

/-- A spin susceptibility and successive field derivatives of currents.
The exchange flow has index zero. -/
structure Drift (χ : Flows → ℝ) (u : Flows →ₗ[ℝ] (Flows → ℝ)) : Prop where
  first : ∀ x, u (axis 0) x = -direction χ x (shift x)
  next : ∀ i x, u (axis (i+1)) x = -direction (u (axis i)) x (shift x)

namespace Drift

variable {M χ : Flows → ℝ} {C : ℝ} {u : Flows →ₗ[ℝ] (Flows → ℝ)}
    (D : Drift χ u) (S : Static M χ C) (R : Regular M)
include S R

lemma successor {b : Flows} {g : Flows → ℝ}
    (h : ∀ x, direction M x b = -2/C * g x) (x : Flows) :
    direction M x (shift b) = -2/C * (-direction g x (shift x)) := by
  have he := R.boost_deriv S.trace.boost x b
  rw [R.symm,hess] at he
  simp_rw [h] at he
  rw [deriv_const_mul_field] at he
  unfold direction at *
  linarith

include D

theorem axis_gradient (i : ℕ) (x : Flows) :
    direction M x (shift (axis i)) = -2/C * u (axis i) x := by
  induction i generalizing x with
  | zero => rw [D.first]; exact successor S R S.exchange x
  | succ i ih =>
    rw [D.next]
    simpa only [shift_axis] using successor S R ih x

/-- The current in any finite flow measures the derivative of the cut
covariance in its shifted direction. -/
theorem gradient (c x : Flows) : direction M x (shift c) = -2/C * u c x := by
  induction c using Finsupp.induction with
  | zero => simp [direction]
  | single_add i b c _ _ ih =>
    rw [← smul_axis,map_add,map_smul,R.add,R.scale,D.axis_gradient S R,ih,
      map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

theorem slope {c : Flows} (hc : c ≠ 0) (β : ℝ) :
    0 < -deriv (fun t : ℝ => u c (β • c + t • shift c)) 0 :=
  S.potential.drift_slope R S.trace.boost hc S.casimir (D.gradient S R c) β

end Drift

/-- The same speed works at all finite states. No uniform control of
the prefactors in the cone bound is required. -/
def Propagation (χ g : Flows → ℝ) (v : ℝ) : Prop :=
  ∀ x, ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (E : Equilibrium H) (A : Charge E),
      A.drift = g x ∧ A.correlation.χ = χ x ∧ Cone A.correlation v

namespace Propagation

variable {M χ g : Flows → ℝ} {C v : ℝ} {u : Flows →ₗ[ℝ] (Flows → ℝ)}

theorem speed (p : Propagation χ g v) (hv : 0 < v) (x : Flows) :
    |g x| ≤ v * χ x := by
  obtain ⟨H,N,I,T,E,A,hu,hχ,hy⟩ := p x
  rw [← hu,← hχ]
  exact SquareWave.speed A hv hy

theorem upper (p : Propagation χ g v) (hv : 0 < v) (hp : ∀ x, 0 < χ x) :
    v ∈ upperBounds (range fun x => -g x / χ x) := by
  rintro _ ⟨x,rfl⟩
  exact (div_le_iff₀ (hp x)).mpr ((neg_le_abs _).trans (p.speed hv x))

theorem criterion (S : Static M χ C) (R : Regular M) (D : Drift χ u) {c : Flows}
    (hc : c ≠ 0) (p : Propagation χ (u c) v) (hv : 0 < v) :
    VelocityTest M (axis 0) (shift c) C χ (u c) :=
  S.velocity hc _ (D.gradient S R c) ⟨v,p.upper hv S.positive⟩

theorem bound (p : Propagation χ g v) (hv : 0 < v) (hp : ∀ x, 0 < χ x) :
    threshold χ g ≤ v :=
  csSup_le (range_nonempty _) (p.upper hv hp)

end Propagation

end Kpz.ThermalHierarchy
