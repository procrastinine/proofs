import Kpz.ThermalHierarchy.Pressure

/-!
# The two limits in the equilibrium response formula

For each fixed field we take the rapidity to infinity. The coefficient is
the product of two expectations in uncoupled systems. Only after taking
this limit do we differentiate in the field. Both factors vanish at zero
field, so first derivatives at zero suffice.
-/

noncomputable section

open Filter Topology Set

namespace Kpz.ThermalHierarchy

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The isolated register and the boundary expectation in up:eq:6.
Here C is the adjoint Casimir and χ is the single-site susceptibility.
The second argument of the pressure is the uniform magnetic field. -/
structure Boundary (M : E → ℝ) (C χ : ℝ) where
  ι : Type
  [finite : Fintype ι]
  [eq : DecidableEq ι]
  q : ι
  p : ℝ → ℝ → ℕ → E → ℝ
  split : ∀ μ, ∀ᶠ u in atTop, Nonempty (Splitting (p u μ))
  spin : ι → ℝ → ℝ
  edge : ι → E → ℝ → ℝ
  single : ∀ μ x, Tendsto (fun u => u^2 * (p u μ 1 x - p u μ 0 x)) atTop
    (𝓝 (-∑ j, spin j μ * edge j x μ))
  spin_zero : ∀ j, spin j 0 = 0
  edge_zero : ∀ j x, edge j x 0 = 0
  isotropy : ∀ j, HasDerivAt (spin j) (if j = q then χ else 0) 0
  smooth : ∀ j x, DifferentiableAt ℝ (edge j x) 0
  sum_rule : ∀ x, HasDerivAt (edge q x) (-(C/2)*M x) 0

attribute [instance] Boundary.finite Boundary.eq

theorem field_limit {f : ℝ → ℝ} {a : ℝ} (h : HasDerivAt f a 0) (hz : f 0 = 0) :
    Tendsto (fun μ : ℝ => f μ / μ) (𝓝[≠] 0) (𝓝 a) := by
  have he : (slope f 0) = (fun μ : ℝ => f μ / μ) := by
    ext μ
    rw [slope_def_field,hz,sub_zero,sub_zero]
  exact he ▸ hasDerivAt_iff_tendsto_slope.mp h

namespace Boundary

variable {M : E → ℝ} {C χ : ℝ} (B : Boundary M C χ)

def response (μ : ℝ) (x : E) := -∑ j, B.spin j μ * B.edge j x μ

theorem convex_response (μ : ℝ) : ConvexOn ℝ univ (B.response μ) := by
  refine convex_limit (f := fun u x => u^2 * (B.p u μ 1 x - B.p u μ 0 x)) ?_ (B.single μ)
  filter_upwards [B.split μ] with u hu
  obtain ⟨S⟩ := hu
  exact S.excess.smul (sq_nonneg u)

theorem coefficient (x : E) :
    Tendsto (fun μ => (μ^2)⁻¹ * B.response μ x) (𝓝[≠] 0)
      (𝓝 ((C*χ/2) * M x)) := by
  let d (j : B.ι) := deriv (B.edge j x) 0
  have hr := tendsto_finsetSum (f := fun j μ => (B.spin j μ/μ) * (B.edge j x μ/μ))
    (a := fun j => (if j = B.q then χ else 0)*d j)
    Finset.univ fun j _ => (field_limit (B.isotropy j) (B.spin_zero j)).mul
      (field_limit (B.smooth j x).hasDerivAt (B.edge_zero j x))
  have he : -(∑ j, (if j = B.q then χ else 0)*d j) = (C*χ/2)*M x := by
    simp only [ite_mul,zero_mul, Finset.sum_ite_eq',Finset.mem_univ,ite_true,d,
      (B.sum_rule x).deriv]
    ring
  rw [← he]
  refine hr.neg.congr' (Eventually.of_forall fun μ => ?_)
  simp only [response, mul_neg, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Formula up:eq:10 with the limits in their specified order. -/
theorem recover (hC : 0 < C) (hχ : 0 < χ) (x : E) :
    Tendsto (fun μ => (2/(C*χ)) * ((μ^2)⁻¹ * B.response μ x)) (𝓝[≠] 0) (𝓝 (M x)) := by
  have h := (B.coefficient x).const_mul (2/(C*χ))
  rwa [← mul_assoc, show 2/(C*χ) * (C*χ/2) = 1 by field_simp,one_mul] at h

include B in
theorem convex (hC : 0 < C) (hχ : 0 < χ) : ConvexOn ℝ univ M := by
  apply convex_limit _ (B.recover hC hχ)
  exact Eventually.of_forall fun μ =>
    ((B.convex_response μ).smul (show 0 ≤ (μ^2)⁻¹ by positivity)).smul
      (show 0 ≤ 2/(C*χ) by positivity)

end Boundary

end Kpz.ThermalHierarchy
