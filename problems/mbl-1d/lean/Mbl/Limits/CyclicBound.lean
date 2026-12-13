module

public import Mbl.Limits.CyclicPolynomials

/-!
# Passing from cyclic test vectors to all vectors

The sum of a squared approximation error and a squared time increment
cannot decrease upon adding a component orthogonal to the cyclic
subspace. This extends lower bounds proved on finite orbit sums to
arbitrary trial vectors in the Hilbert space.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace Dynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {D : Dynamics E} {x y z : E}

lemma cyclic_zero (D : Dynamics E) (x : E) : x ∈ D.cyclic x :=
  Submodule.subset_span ⟨0, D.zero x⟩

lemma cyclic_translate (hy : y ∈ D.cyclic x) (t : ℝ) : D.U t y ∈ D.cyclic x := by
  induction hy using Submodule.span_induction with
  | mem _ hz =>
    obtain ⟨s, rfl⟩ := hz
    exact Submodule.subset_span ⟨t+s, D.add t s x⟩
  | zero => simp
  | add _ _ _ _ hp hq =>
    rw [map_add]
    exact (D.cyclic x).add_mem hp hq
  | smul c _ _ hp =>
    rw [map_smul]
    exact (D.cyclic x).smul_mem c hp

lemma cyclic_orthogonal_translate (hz : z ∈ (D.cyclic x)ᗮ) (t : ℝ) :
    D.U t z ∈ (D.cyclic x)ᗮ := by
  rw [Submodule.mem_orthogonal] at hz ⊢
  intro y hy
  have he := (D.U t).inner_map_map (D.U (-t) y) z
  rwa [← D.add, add_neg_cancel, D.zero, hz _ (cyclic_translate hy _)] at he

/-- Squared error plus an independent penalty for changes after time t. -/
def penalty (D : Dynamics E) (x : E) (t A B : ℝ) (y : E) : ℝ :=
  A * ‖x-y‖^2 + B * ‖D.U t y - y‖^2

lemma penalty_orthogonal {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (t : ℝ)
    (hy : y ∈ D.cyclic x) (hz : z ∈ (D.cyclic x)ᗮ) :
    D.penalty x t A B y ≤ D.penalty x t A B (y+z) := by
  have hnorm {u v : E} (hu : u ∈ D.cyclic x) (hv : v ∈ (D.cyclic x)ᗮ) :
      ‖u‖^2 ≤ ‖u+v‖^2 := by
    rw [Submodule.mem_orthogonal] at hv
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (hv u hu)
    rw [sq, sq, h]
    exact le_add_of_nonneg_right (by positivity)
  unfold penalty
  apply add_le_add
  · rw [← sub_sub, sub_eq_add_neg (x-y)]
    exact mul_le_mul_of_nonneg_left
      (hnorm ((D.cyclic x).sub_mem (D.cyclic_zero x) hy) ((D.cyclic x)ᗮ.neg_mem hz)) ha
  · rw [map_add, add_sub_add_comm]
    exact mul_le_mul_of_nonneg_left
      (hnorm ((D.cyclic x).sub_mem (cyclic_translate hy _) hy)
        ((D.cyclic x)ᗮ.sub_mem (cyclic_orthogonal_translate hz _) hz)) hb

variable [CompleteSpace E]

/-- An estimate established only for finite linear combinations of orbit
vectors applies also to trial vectors outside the cyclic subspace. -/
theorem penalty_extension {t A B c : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hp : ∀ y ∈ D.cyclic x, c ≤ D.penalty x t A B y) (q : E) :
    c ≤ D.penalty x t A B q := by
  let z := (D.cyclic x)ᗮ.starProjection q
  have hz : z ∈ (D.cyclic x)ᗮ := (D.cyclic x)ᗮ.starProjection_apply_mem _
  have hq : q-z ∈ (D.cyclic x).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    exact Submodule.sub_starProjection_mem_orthogonal _
  have hc : Continuous (fun y => D.penalty x t A B (y+z)) := by unfold penalty; fun_prop
  have h : q-z ∈ {y | c ≤ D.penalty x t A B (y+z)} :=
    closure_minimal (s := (D.cyclic x : Set E)) (fun y hy =>
      (hp y hy).trans (penalty_orthogonal ha hb t hy hz))
      (isClosed_le continuous_const hc) hq
  change c ≤ D.penalty x t A B (q-z+z) at h
  rwa [sub_add_cancel] at h

end Dynamics

end Mbl.Limits
