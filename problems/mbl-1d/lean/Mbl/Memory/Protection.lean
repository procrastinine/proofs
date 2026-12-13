module

public import Mbl.Memory.Dynamics
public import Mathlib.Tactic.GCongr

/-!
# Distant disturbances and boundary interactions

All estimates hold in a unital complex C*-algebra. A comparison of two
Hamiltonians bounds the effect of removing long terms. For conservation
of a local observable, the omitted terms can have large norm provided
they commute with a second approximation localized away from the boundary.

-/

@[expose] public section

noncomputable section

namespace Mbl.Memory

open NormedSpace

variable {A : Type*} [CStarAlgebra A] {H K B X Y Q R : A}

/-- Crude norm bound for a single commutator. -/
theorem commutator_le (X Y : A) : ‖X * Y - Y * X‖ ≤ 2 * ‖X‖ * ‖Y‖ := by
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_mul_le X Y, norm_mul_le Y X]

/-- A spin can be protected by a conserved copy of the isolated dynamics
even when the contact term has large norm. Only the part of the copy
that fails to commute with the contact term matters. -/
theorem boundary_motion (hH : IsSelfAdjoint H) (hQ : Commute K Q)
    (hR : Commute (H - K) R) (X : A) (t : ℝ) :
    ‖orbit H X t - X‖ ≤ 2 * ‖X - Q‖ + |t| * (2 * ‖H - K‖ * ‖Q - R‖) := by
  have he : H * Q - Q * H = (H - K) * (Q - R) - (Q - R) * (H - K) := by
    rw [mul_sub, sub_mul Q R, hR.eq, sub_mul, mul_sub Q H, hQ.eq]
    abel
  refine (motion_le hH X Q t).trans ?_
  rw [he]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (commutator_le _ _) (abs_nonneg _))

theorem orbit_mul (hH : IsSelfAdjoint H) (X Y : A) (t : ℝ) :
    orbit H (X * Y) t = orbit H X t * orbit H Y t := by
  have he := (Unitary.mem_iff.mp (propagator_unitary hH t)).1
  let U := propagator H t
  change U * (X * Y) * star U = U * X * star U * (U * Y * star U)
  rw [mul_assoc (U * X), ← mul_assoc (star U), ← mul_assoc (star U), show star U * U = 1 from he,
    one_mul]
  simp only [mul_assoc]

theorem propagator_add (h : Commute H K) (t : ℝ) :
    propagator (H + K) t = propagator H t * propagator K t := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  simp only [propagator, smul_add]
  exact exp_add_of_commute ((((h.smul_left Complex.I).smul_right Complex.I).smul_left t).smul_right t)

theorem orbit_add (h : Commute H K) (X : A) (t : ℝ) :
    orbit (H + K) X t = orbit H (orbit K X t) t := by
  simp only [orbit, mixedOrbit, propagator_add h, star_mul, mul_assoc]

/-- Duhamel estimate without a factor depending on either absolute energy. -/
theorem propagator_distance (hH : IsSelfAdjoint H) (hK : IsSelfAdjoint K) (t : ℝ) :
    ‖propagator H t - propagator K t‖ ≤ |t| * ‖H - K‖ := by
  have h := mixedOrbit_motion hH hK 1 t
  have hu := propagator_unitary hK t
  rw [mixedOrbit, mul_one, mul_one, one_mul, ← CStarRing.norm_mul_mem_unitary _ hu, sub_mul,
    mul_assoc, (Unitary.mem_iff.mp hu).1, mul_one, one_mul] at h
  exact h

/-- Changing the Hamiltonian by `E` changes an observable at speed at
most `2 ‖E‖ ‖X‖`. -/
theorem orbit_distance (hH : IsSelfAdjoint H) (hK : IsSelfAdjoint K) (X : A) (t : ℝ) :
    ‖orbit H X t - orbit K X t‖ ≤ 2 * |t| * ‖H - K‖ * ‖X‖ := by
  let U := propagator H t
  let V := propagator K t
  have hu : U ∈ unitary A := propagator_unitary hH t
  have hv : V ∈ unitary A := propagator_unitary hK t
  have he : orbit H X t - orbit K X t = (U - V) * X * star U + V * (X * star (U - V)) := by
    change U * X * star U - V * X * star V = _
    rw [star_sub]
    noncomm_ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hu), CStarRing.norm_mem_unitary_mul _ hv]
  refine (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_
  rw [norm_star]
  have hd : ‖U - V‖ ≤ |t| * ‖H - K‖ := propagator_distance hH hK t
  linarith [mul_le_mul_of_nonneg_right hd (norm_nonneg X)]

/-- If two pieces of the Hamiltonian commute and each acts on at most
one of the observables, their commutator norm is constant in time. -/
theorem commuting_split (hK : IsSelfAdjoint K) (hB : IsSelfAdjoint B)
    (hkb : Commute K B) (hky : Commute K Y) (hbx : Commute B X) (t : ℝ) :
    ‖orbit (K + B) X t * Y - Y * orbit (K + B) X t‖ = ‖X * Y - Y * X‖ := by
  rw [orbit_add hkb, orbit_eq_of_commute hB hbx, ← orbit_norm hK (X * Y - Y * X) t,
    orbit_sub, orbit_mul hK, orbit_mul hK, orbit_eq_of_commute hK hky]

/-- The part omitted from a commuting split controls the spreading speed.
The full Hamiltonian can be arbitrary. -/
theorem perturbed_split (hH : IsSelfAdjoint H) (hK : IsSelfAdjoint K)
    (hB : IsSelfAdjoint B) (hkb : Commute K B) (hky : Commute K Y)
    (hbx : Commute B X) (t : ℝ) :
    ‖orbit H X t * Y - Y * orbit H X t‖ ≤
      ‖X * Y - Y * X‖ + 4 * |t| * ‖H - (K + B)‖ * ‖X‖ * ‖Y‖ := by
  let Z := orbit (K + B) X t
  have he : orbit H X t * Y - Y * orbit H X t =
      (Z * Y - Y * Z) + ((orbit H X t - Z) * Y - Y * (orbit H X t - Z)) := by noncomm_ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  refine add_le_add (commuting_split hK hB hkb hky hbx t).le ((commutator_le _ _).trans ?_)
  have hd : ‖orbit H X t - Z‖ ≤ 2 * |t| * ‖H - (K + B)‖ * ‖X‖ :=
    orbit_distance hH (hK.add hB) X t
  linarith [mul_le_mul_of_nonneg_right hd (norm_nonneg Y)]

/-- Comparing to localized approximations of both observables costs a
time-independent error. -/
theorem approx_commutator (hH : IsSelfAdjoint H) (X Y X₀ Y₀ : A) (t : ℝ) :
    ‖orbit H X t * Y - Y * orbit H X t‖ ≤
      ‖orbit H X₀ t * Y₀ - Y₀ * orbit H X₀ t‖ +
      2 * ‖X - X₀‖ * ‖Y‖ + 2 * ‖X₀‖ * ‖Y - Y₀‖ := by
  have he : orbit H X t * Y - Y * orbit H X t =
      (orbit H X₀ t * Y₀ - Y₀ * orbit H X₀ t) +
      (orbit H (X - X₀) t * Y - Y * orbit H (X - X₀) t) +
      (orbit H X₀ t * (Y - Y₀) - (Y - Y₀) * orbit H X₀ t) := by
    rw [orbit_sub]
    noncomm_ring
  rw [he]
  refine (norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
  · simpa only [orbit_norm hH] using commutator_le (orbit H (X - X₀) t) Y
  · simpa only [orbit_norm hH] using commutator_le (orbit H X₀ t) (Y - Y₀)

end Mbl.Memory
