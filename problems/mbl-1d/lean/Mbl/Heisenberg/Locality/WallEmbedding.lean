module

public import Mbl.Heisenberg.Locality.WallMeasurement

/-!
# Adding spins beyond the part of a wall that evolves

When a propagator acts on a subsystem, the extra spins retain their
initial orientations. They contribute zero to the number of overturned
spins, even though they can change the two charge readings separately.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.LateTime
open scoped Matrix.Norms.L2Operator

namespace Locality

variable {Λ Γ : Finset ℤ}

@[simp] theorem restrictConfig_wall (h : Λ ⊆ Γ) (x : ℤ) :
    restrictConfig h (wall Γ x) = wall Λ x := rfl

/-- Spectator spins cancel from a difference of two readings, even
when their initial values are arbitrary. -/
theorem count_difference (h : Λ ⊆ Γ) (x : ℤ) (s r : Config Γ)
    (hs : ∀ j : ↥Γ, j.val ∉ Λ → s j = r j) :
    count Γ x r - count Γ x s =
      count Λ x (restrictConfig h r) - count Λ x (restrictConfig h s) := by
  rw [count, count, count, count, ← sum_sub_distrib, ← sum_sub_distrib]
  let e := siteInclusion h
  let S := univ.image e
  rw [← sum_subset (subset_univ S), sum_image (e.injective.injOn)]
  · rfl
  · intro j _ hj
    have he : j.val ∉ Λ := by
      intro hm
      obtain ⟨i,rfl⟩ := (siteInclusion_range h j).mpr hm
      exact hj (mem_image_of_mem e (mem_univ i))
    rw [hs j he, sub_self]

theorem wallReadout_embed (h : Λ ⊆ Γ) (U : Op Λ) (x : ℤ) (a : ℝ) :
    wallReadout (embed h U) x a = wallReadout U x a := by
  have he (s : Config Γ) : (tailProjection Γ x a * embed h U) s (wall Γ x) =
      embed h (tailProjection Λ x a * U) s (wall Γ x) := by
    rw [tailProjection, diagonal_mul, embed_apply, embed_apply]
    by_cases hs : ∀ j : ↥Γ, j.val ∉ Λ → s j = wall Γ x j
    · rw [ite_eq_left hs, ite_eq_left hs, tailProjection, diagonal_mul, count_difference h x s _ hs, restrictConfig_wall]
    · rw [ite_eq_right hs, ite_eq_right hs, mul_zero]
  rw [wallReadout, wallReadout, diag_apply, diag_apply, Matrix.mul_apply]
  simp_rw [he]
  rw [← Matrix.mul_apply, ← map_star, ← map_mul, embed_apply,
    ite_eq_left (fun _ _ => rfl), restrictConfig_wall]

end Locality

end Mbl.Heisenberg
