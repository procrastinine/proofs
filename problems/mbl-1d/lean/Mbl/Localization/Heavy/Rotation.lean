module

public import Mbl.Memory.Protection

/-!
# A local rotation at a large field

A generator is chosen to cancel one off-diagonal interaction to first
order. The remainder depends on the norm of that interaction and
the terms meeting the generator. The field being eliminated and the
whole commuting exterior can be arbitrarily large.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Heavy

open Mbl.Memory


variable {A : Type*} [CStarAlgebra A] {D B G H K F : A}

/-- First-order cancellation with a remainder controlled by the change
of the removed interaction under the rotation. -/
theorem cancel (hg : IsSelfAdjoint G) (h : Complex.I • (G * D - D * G) = -B) :
    ‖orbit G D 1 - (D - B)‖ ≤ ‖G * B - B * G‖ := by
  let f := fun u : ℝ => orbit G D u + u • B
  let f' := fun u : ℝ => B - orbit G B u
  have hd (u : ℝ) : HasDerivAt f (f' u) u := by
    have hh := (mixedOrbit_hasDerivAt hg G D u).add ((hasDerivAt_id' u).smul_const B)
    rw [h] at hh
    simpa only [f, f', orbit, mixedOrbit, one_smul, neg_mul, mul_neg,
      sub_eq_add_neg, add_comm B] using! hh
  have hb (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) : ‖f' u‖ ≤ ‖G * B - B * G‖ := by
    rw [show f' u = _ from rfl, norm_sub_rev]
    exact (orbit_motion hg B u).trans (mul_le_of_le_one_left (norm_nonneg _)
      (by rw [abs_of_nonneg hu.1]; exact hu.2))
  have ht := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.Icc (0:ℝ) 1) (f := f) (f' := f')
    (fun u _ => (hd u).hasDerivWithinAt) hb (convex_Icc _ _)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simp only [f, zero_smul, one_smul, orbit_zero, add_zero, sub_zero, norm_one, mul_one] at ht
  rwa [show orbit G D 1 - (D - B) = orbit G D 1 + B - D by abel]

/-- The split Hamiltonian retains all interactions except B. Here K
contains the nearby terms, including B, and F denotes the untouched
exterior. No spectral condition is imposed on either K or F. -/
theorem split_error (hg : IsSelfAdjoint G)
    (h : Complex.I • (G * D - D * G) = -B) (hf : Commute G F) (K : A) :
    ‖orbit G (D + K + F) 1 - (D + K + F - B)‖ ≤
      2 * ‖G‖ * (‖B‖ + ‖K‖) := by
  have he : orbit G (D + K + F) 1 = orbit G D 1 + orbit G K 1 + F := by
    conv_rhs => rhs; rw [← orbit_eq_of_commute hg hf 1]
    simp only [orbit, mixedOrbit, mul_add, add_mul]
  rw [he, show orbit G D 1 + orbit G K 1 + F - (D + K + F - B) =
      (orbit G D 1 - (D - B)) + (orbit G K 1 - K) by abel, mul_add]
  have hh := orbit_motion hg K 1
  rw [abs_one, one_mul] at hh
  exact (norm_add_le _ _).trans (add_le_add ((cancel hg h).trans (commutator_le _ _))
    (hh.trans (commutator_le _ _)))

theorem rotation_size (hg : IsSelfAdjoint G) : ‖propagator G 1 - 1‖ ≤ ‖G‖ := by
  simpa [propagator] using propagator_distance hg (show IsSelfAdjoint (0:A) from star_zero _) 1

/-- Duhamel comparison through an approximate intertwiner. The
basis change is paid for once, even on a long time interval. -/
theorem rotated_dynamics (hg : IsSelfAdjoint G) (hh : IsSelfAdjoint H)
    (hk : IsSelfAdjoint K) (t : ℝ) :
    ‖propagator H t - propagator K t‖ ≤
      2 * ‖G‖ + |t| * ‖orbit G H 1 - K‖ := by
  let V := propagator G 1
  have hv : V ∈ unitary A := propagator_unitary hg _
  have he : ‖K*V - V*H‖ = ‖orbit G H 1 - K‖ := by
    rw [← CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hv),
      sub_mul, mul_assoc K, (Unitary.mem_iff.mp hv).2, mul_one, norm_sub_rev]
    rfl
  have ht := mixedOrbit_motion_le hk hh 1 V t
  rw [mixedOrbit, mul_one, ← CStarRing.norm_mul_mem_unitary _ (propagator_unitary hh t),
    sub_mul, mul_assoc, (Unitary.mem_iff.mp (propagator_unitary hh t)).1, mul_one, one_mul,
    norm_sub_rev, norm_sub_rev (1:A) V, he] at ht
  exact ht.trans (add_le_add (mul_le_mul_of_nonneg_left (rotation_size hg)
    (by positivity)) le_rfl)

end Mbl.Localization.Heavy
