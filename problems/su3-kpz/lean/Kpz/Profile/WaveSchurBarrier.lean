module

public import Kpz.Profile.WaveSchurMesh

/-!
# Global barriers for the rescaled Schur coefficients
-/

@[expose] public section

noncomputable section

open Real Filter Set Finset
open scoped Topology

namespace Kpz.Profile.Schur

open Axis

namespace Mesh

variable (A : Mesh)


def roof (x : ℝ) := 4 + x^2

lemma roof_zero : A.q 0 ≤ roof (A.s 0) := by
  have hh := A.pos
  have hu : A.h^3 ≤ 1 := pow_le_one₀ hh.le (by linarith [A.small])
  rw [boundary,s_zero,roof]
  field_simp
  nlinarith [sq_nonneg (A.h^2)]

lemma minimum :
    ∃ i, ∀ j, roof (A.s i) - A.q i ≤ roof (A.s j) - A.q j := by
  apply Filter.Tendsto.exists_forall_le
  rw [Nat.cofinite_eq_atTop]
  refine tendsto_atTop.2 fun r => ?_
  filter_upwards [A.goes_right.eventually (eventually_ge_atTop (r+A.q 0))] with j hj
  have hq := A.decreases.antitone (Nat.zero_le j)
  change _ ≤ roof (A.s j) - A.q j
  rw [roof]
  nlinarith only [hj,hq,sq_nonneg (A.s j - 1/2)]

lemma curvature_roof {i : ℕ} (hi : 0 < i) :
    roof (A.s (i-1)) + roof (A.s (i+1)) - 2*roof (A.s i) = 2 * A.h^2 := by
  have he : A.s (i-1) = A.s i - A.h := by
    rw [eq_sub_iff_add_eq,← step,Nat.sub_add_cancel hi]
  rw [step, he, roof,roof,roof]
  ring

/-- The polynomial supersolution is independent of the mesh. -/
theorem upper (j : ℕ) : A.q j ≤ 4 + (A.s j)^2 := by
  obtain ⟨i,him⟩ := A.minimum
  suffices h : A.q i ≤ roof (A.s i) by
    change A.q j ≤ roof (A.s j)
    linarith only [him j,h]
  by_contra! h
  have hi : 0 < i := Nat.pos_of_ne_zero fun e => by
    subst i
    exact h.not_ge A.roof_zero
  have ha : A.q (i-1) + A.q (i+1) - 2*A.q i ≤ 2*A.h^2 := by
    linarith only [him (i-1),him (i+1),A.curvature_roof hi]
  have hb := mul_le_mul_of_nonneg_right ha (A.gap hi).le
  rw [A.recurrence] at hb
  have hc : A.q i * (A.s i + 2 * A.q i ^ 2) ≤ 2 * (1 - (A.h * A.q i)^2) := by
    apply le_of_mul_le_mul_left _ (pow_pos A.pos 2)
    linarith only [hb]
  rw [roof] at h
  have h₁ : 4 < A.q i := by linarith [sq_nonneg (A.s i)]
  have h₂ : 2 < A.s i + 2 * (A.q i)^2 := by
    nlinarith only [h,h₁,sq_nonneg (A.s i+1/2)]
  nlinarith only [hc,h₁,h₂,sq_nonneg (A.h*A.q i)]

end Mesh

end Kpz.Profile.Schur

