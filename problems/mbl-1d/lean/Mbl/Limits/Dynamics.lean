module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Conserved components in the Hilbert space of a state

The argument uses only a strongly continuous unitary group, so it
applies to dynamics on the Hilbert space of a finite or infinite
trace. The orthogonal complement of all differences x − U(t)x is
the invariant subspace. Projection onto it defines the memory.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

/-- A strongly continuous group of unitary operators. -/
structure Dynamics (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  U : ℝ → E ≃ₗᵢ[ℂ] E
  zero : ∀ x, U 0 x = x
  add : ∀ s t x, U (s+t) x = U s (U t x)
  continuous : ∀ x, Continuous (fun t => U t x)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace Dynamics

variable (D : Dynamics E)

/-- Algebraic span of differences from time translates. -/
def differences : Submodule ℂ E :=
  Submodule.span ℂ (Set.range (fun p : ℝ × E => p.2 - D.U p.1 p.2))

/-- The closed fixed subspace of the dynamics. -/
def fixed : Submodule ℂ E := D.differencesᗮ

theorem mem_fixed {y : E} : y ∈ D.fixed ↔ ∀ t, D.U t y = y := by
  rw [fixed, Submodule.mem_orthogonal]
  constructor
  · intro h t
    have he (x : E) : ⟪y - D.U t y, D.U t x⟫_ℂ = 0 := by
      have hz := inner_eq_zero_symm.mp (h (x - D.U t x)
        (Submodule.subset_span ⟨(t,x), rfl⟩))
      rw [inner_sub_right, sub_eq_zero] at hz
      rw [inner_sub_left, LinearIsometryEquiv.inner_map_map, hz, sub_self]
    obtain ⟨x, hx⟩ := (D.U t).surjective (y - D.U t y)
    have hh := he x
    rw [hx, inner_self_eq_zero, sub_eq_zero] at hh
    exact hh.symm
  · intro h x hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨t, w⟩, rfl⟩ := hz
      change ⟪w - D.U t w, y⟫_ℂ = 0
      have he := (D.U t).inner_map_map w y
      rw [h t] at he
      rw [inner_sub_left, he, sub_self]
    | zero => exact inner_zero_left _
    | add _ _ _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
    | smul _ _ _ hu => rw [inner_smul_left, hu, mul_zero]

variable [CompleteSpace E]

instance : D.fixed.HasOrthogonalProjection := by
  unfold fixed
  infer_instance

/-- The conserved component of the initial vector. -/
def conserved (x : E) : E := D.fixed.starProjection x

/-- The weight of this component, without assuming unit normalization. -/
def memory (x : E) : ℝ := ‖D.conserved x‖ ^ 2

lemma conserved_fixed (x : E) (t : ℝ) : D.U t (D.conserved x) = D.conserved x :=
  D.mem_fixed.mp (D.fixed.starProjection_apply_mem x) t

lemma norm_conserved (x : E) : ‖D.conserved x‖ ≤ ‖x‖ :=
  D.fixed.norm_starProjection_apply_le x

lemma transient (x : E) : x - D.conserved x ∈ D.differences.topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  exact Submodule.sub_starProjection_mem_orthogonal (K := D.fixed) x

lemma inner_conserved (x : E) : ⟪x, D.conserved x⟫_ℂ = (D.memory x : ℂ) := by
  have he := Submodule.starProjection_inner_eq_zero x (D.conserved x)
    (D.fixed.starProjection_apply_mem x)
  change ⟪x - D.conserved x, D.conserved x⟫_ℂ = 0 at he
  rw [inner_sub_left, sub_eq_zero, inner_self_eq_norm_sq_to_K] at he
  rw [he, memory, Complex.ofReal_pow]
  rfl

lemma inner_invariant (x : E) (t : ℝ) :
    ⟪D.U t x, D.conserved x⟫_ℂ = (D.memory x : ℂ) := by
  have he := (D.U t).inner_map_map x (D.conserved x)
  rwa [D.conserved_fixed, D.inner_conserved] at he

end Dynamics

end Mbl.Limits
