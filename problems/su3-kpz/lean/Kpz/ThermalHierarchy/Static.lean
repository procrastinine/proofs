import Kpz.ThermalHierarchy.Boundary
import Kpz.ThermalHierarchy.Boost

/-!
# The exceptional-temperature criterion for a hierarchy of conserved flows

The input consists of the boundary response and the trace identities,
together with the relation between the exchange derivative and the
susceptibility. The susceptibility and the flow velocities are evaluated
in arbitrary equilibrium states. The index of exchange is zero.
-/

noncomputable section

open Set Filter Topology

namespace Kpz.ThermalHierarchy

/-- Static identities before taking consequences for the zeros. -/
structure Static (M χ : Flows → ℝ) (C : ℝ) where
  trace : TraceData M
  edges : trace.Edges
  boundary : Boundary M C (χ 0)
  zero : M 0 = 0
  casimir : 0 < C
  positive : ∀ x, 0 < χ x
  exchange : ∀ x, direction M x (axis 0) = -2/C * χ x

namespace Static

variable {M χ : Flows → ℝ} {C : ℝ} (S : Static M χ C)
include S

theorem potential : CutPotential M :=
  S.trace.potential S.edges S.zero (S.boundary.convex S.casimir (S.positive 0))

theorem gradient (c : Flows) : direction M 0 c = -2/C * χ 0 * c 0 := by
  obtain ⟨y,hy⟩ := split_flow c
  conv => lhs; rw [hy]
  rw [S.potential.direction_add,S.potential.direction_smul,S.exchange,S.trace.trace_gradient]
  ring

theorem trace_overlap (c : Flows) : overlap M C c 0 = 2 * χ 0 * c 0 := by
  rw [overlap_zero,← direction_ray,zero_smul,S.gradient]
  have := S.casimir
  field_simp

theorem pure (β : ℝ) : 0 < overlap M C (axis 0) β := by
  apply S.potential.no_cancellation S.casimir
  intro x
  rw [S.exchange]
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) S.casimir) (S.positive x)

/-- The sign, location and simplicity in us:thm:static. -/
theorem cancellation {c : Flows} (hc : c ≠ 0) {β : ℝ} (hz : overlap M C c β = 0) :
    deriv (overlap M C c) β < 0 ∧
    (∀ t, overlap M C c t = 0 ↔ t = β) ∧
    (0 < β ↔ 0 < c 0) ∧ (β < 0 ↔ c 0 < 0) := by
  have h := S.potential.cancellation S.casimir hc hz
  have hp := mul_pos (show (0:ℝ) < 2 by norm_num) (S.positive 0)
  have hn : 2 * χ 0 * c 0 < 0 ↔ c 0 < 0 := by
    simpa using (mul_lt_mul_iff_right₀ hp (b := c 0) (c := 0))
  simpa only [S.trace_overlap, mul_pos_iff_of_pos_left hp, hn] using h

theorem trace_only {c : Flows} (hc : c ≠ 0) (hz : c 0 = 0) (β : ℝ) :
    overlap M C c β = 0 ↔ β = 0 :=
  (S.cancellation hc (β := 0) (by rw [S.trace_overlap,hz,mul_zero])).2.1 β

/-- A velocity for the preceding flow controls a possible cancellation.
Only the derivatives along that flow's successor and along exchange
are required. -/
theorem velocity {c : Flows} (hc : c ≠ 0) (u : Flows → ℝ)
    (hflow : ∀ x, direction M x (shift c) = -2/C * u x)
    (hs : BddAbove (range fun x => -u x / χ x)) :
    VelocityTest M (axis 0) (shift c) C χ u := by
  refine ⟨S.potential,S.casimir,?_,S.positive,?_,?_,hs⟩
  · intro h hz
    apply hc
    ext i
    have he := DFunLike.congr_fun hz (i+1)
    simpa [axis,shift_succ] using he
  · have he := hflow 0
    rw [S.trace.trace_gradient] at he
    exact (mul_eq_zero.mp he.symm).resolve_left
      (div_ne_zero (by norm_num) S.casimir.ne')
  · intro x h
    rw [S.potential.direction_add,S.potential.direction_smul,S.exchange,hflow]
    ring

/-- The rectangular type A normalization follows already from the
boost relation and the response in the exchange direction. -/
theorem typeA {K : Flows → ℝ} {d κ : ℝ} (hκ : 0 < κ) (hd : C = 2*d)
    (hk : K 0 = 0)
    (hdiff : ∀ x e, Differentiable ℝ (fun t : ℝ => K (x + t • e)))
    (hadd : ∀ x e f, direction K x (e + f) = direction K x e + direction K x f)
    (hex : ∀ x, direction K x (axis 0) = χ x / κ)
    (hb : ∀ x, direction K x (shift x) = 0) (x : Flows) :
    K x = -d * M x / κ := by
  let D (y : Flows) := K y + (d/κ)*M y
  have diff (y e : Flows) : Differentiable ℝ (fun t : ℝ => D (y + t • e)) :=
    (hdiff y e).add ((S.potential.line_diff y e).const_mul _)
  have he (y e : Flows) : direction D y e =
      direction K y e + (d/κ)*direction M y e :=
    (((hdiff y e 0).hasDerivAt).add
      ((S.potential.line_diff y e 0).hasDerivAt.const_mul _)).deriv
  have h : D x = D 0 := by
    refine boost_constant D diff ?_ ?_ ?_ x
    · intro y a b
      rw [he,he,he,hadd,S.potential.direction_add]
      ring
    · intro y
      rw [he,hex,S.exchange,hd]
      have hpos := S.casimir
      have : 0 < d := by linarith
      field_simp
      ring
    · intro y
      rw [he,hb,S.trace.boost,mul_zero,add_zero]
  simp only [D,S.zero,hk,mul_zero,add_zero] at h
  rw [show -d * M x / κ = -(d/κ*M x) by ring]
  exact eq_neg_of_add_eq_zero_left h

end Static

end Kpz.ThermalHierarchy
