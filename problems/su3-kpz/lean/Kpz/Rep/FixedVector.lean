import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# A fixed vector in every orbit coset of an isometric action

Let a group `G` act linearly and isometrically on a finite-dimensional inner product space `F`,
and let `t ∈ F`.  With `D` the span of the vectors `g • t - t`, the vector `t - P_D t` is fixed by
`G` (`exists_fixed_sub_mem_span`).  Indeed `D` is `G`-stable, so `g • s - s ∈ D` for
`s = t - P_D t`, while `g • s` is orthogonal to `D` because `g` is an isometry and `D` is stable
under `g⁻¹`; hence `g • s - s ∈ D ⊓ Dᗮ = 0`.

This replaces Haar averaging in the proof of thm:mixture: applied to the
conjugation action on operators with the Hilbert–Schmidt inner product, it produces from a
rank-one operator an operator in the commutant with the same pairings
(`Kpz.Rep.class_expansion`).
-/

noncomputable section
open scoped InnerProductSpace

namespace Kpz.Rep

variable {G : Type*} [Group G] {𝕜 : Type*} [RCLike 𝕜] {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

omit [FiniteDimensional 𝕜 F] in
/-- The span of `g • t - t` is stable under the action. -/
lemma span_orbit_sub_stable (R : G →* (F →ₗ[𝕜] F)) (t : F) (g : G) {y : F}
    (hy : y ∈ Submodule.span 𝕜 (Set.range fun h => R h t - t)) :
    R g y ∈ Submodule.span 𝕜 (Set.range fun h => R h t - t) := by
  set D := Submodule.span 𝕜 (Set.range fun h => R h t - t)
  have hle : D ≤ D.comap (R g) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨h, rfl⟩
    have e : R g (R h t - t) = (R (g * h) t - t) - (R g t - t) := by
      rw [map_sub, map_mul, mul_apply_eq_comp]
      abel
    change R g (R h t - t) ∈ D
    rw [e]
    exact D.sub_mem (Submodule.subset_span ⟨g * h, rfl⟩) (Submodule.subset_span ⟨g, rfl⟩)
  exact hle hy

/-- **A fixed vector in the coset `t + span{g • t - t}`** for an isometric linear action. -/
theorem exists_fixed_sub_mem_span (R : G →* (F →ₗ[𝕜] F))
    (hR : ∀ g x y, ⟪R g x, R g y⟫_𝕜 = ⟪x, y⟫_𝕜) (t : F) :
    ∃ d ∈ Submodule.span 𝕜 (Set.range fun h => R h t - t), ∀ g, R g (t - d) = t - d := by
  set D := Submodule.span 𝕜 (Set.range fun h => R h t - t)
  refine ⟨D.starProjection t, D.starProjection_apply_mem t, fun g => ?_⟩
  set s := t - D.starProjection t
  have hs : s ∈ Dᗮ := D.sub_starProjection_mem_orthogonal t
  have h1 : R g s - s ∈ D := by
    have e : R g s - s = (R g t - t) - (R g (D.starProjection t) - D.starProjection t) := by
      simp only [s, map_sub]
      abel
    rw [e]
    exact D.sub_mem (Submodule.subset_span ⟨g, rfl⟩)
      (D.sub_mem (span_orbit_sub_stable R t g (D.starProjection_apply_mem t))
        (D.starProjection_apply_mem t))
  have h2 : R g s ∈ Dᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hu' : R g⁻¹ u ∈ D := span_orbit_sub_stable R t g⁻¹ hu
    have e : u = R g (R g⁻¹ u) := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    rw [e, hR]
    exact (Submodule.mem_orthogonal _ _).1 hs _ hu'
  have h3 : R g s - s ∈ D ⊓ Dᗮ := ⟨h1, Dᗮ.sub_mem h2 hs⟩
  rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at h3
  exact h3

end Kpz.Rep
