module

public import Mbl.Memory.Protection
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Two comparison estimates for Heisenberg evolution

Conjugating a local observable by a relative propagator reduces the
difference of two evolutions to a commutator. When a single interaction
is removed, the relative propagators in two volumes can themselves be
compared in terms of the motion of that interaction. Both estimates are
independent of the norms of the full Hamiltonians.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Locality

open NormedSpace Mbl.Memory

private theorem exp_bound {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f g : ℝ → A} {C : ℝ} (hC : 0 ≤ C) (hd : ∀ t, HasDerivAt f (g t) t)
    (hb : ∀ t, ‖g t‖ ≤ 8 * C * Real.exp (8 * |t|)) (t : ℝ) :
    ‖f t - f 0‖ ≤ C * Real.exp (8 * |t|) := by
  let F := fun u : ℝ => f (t*u) - f 0
  let G := fun u : ℝ => t • g (t*u)
  let B := fun u : ℝ => C * Real.exp ((8 * |t|) * u)
  let D := fun u : ℝ => C * (Real.exp ((8 * |t|) * u) * (8 * |t|))
  have hF (u : ℝ) : HasDerivAt F (G u) u := by
    have h := (hd (t*u)).scomp u ((hasDerivAt_id' u).const_mul t)
    rw [mul_one] at h
    exact h.sub_const (f 0)
  have hB (u : ℝ) : HasDerivAt B (D u) u := by
    simpa only [mul_one] using (((hasDerivAt_id' u).const_mul (8*|t|)).exp.const_mul C)
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun u => (hF u).continuousAt
  have hg (u : ℝ) (hu : u ∈ Set.Ico (0 : ℝ) 1) : ‖G u‖ ≤ D u := by
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (hb (t*u)) (abs_nonneg t)).trans_eq ?_
    unfold D
    rw [abs_mul, abs_of_nonneg hu.1, ← mul_assoc 8]
    ring
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1)
    hc.continuousOn (fun u _ => (hF u).hasDerivWithinAt)
    (show ‖F 0‖ ≤ B 0 by simpa [F, B] using hC) hB hg (x := 1) ⟨zero_le_one, le_rfl⟩
  simpa only [F, B, mul_one] using h

variable {A : Type*} [CStarAlgebra A] {G H : A} {C : ℝ}

/-- Apply the dynamics for `H`, then undo the dynamics for `G`. -/
def relative (G H : A) (t : ℝ) : A := star (propagator G t) * propagator H t

@[simp] theorem relative_zero (G H : A) : relative G H 0 = 1 := by simp [relative]

theorem relative_unitary (hG : IsSelfAdjoint G) (hH : IsSelfAdjoint H) (t : ℝ) :
    relative G H t ∈ unitary A :=
  (unitary A).mul_mem (Unitary.star_mem (propagator_unitary hG t)) (propagator_unitary hH t)

theorem relative_deriv (hG : IsSelfAdjoint G) (H : A) (t : ℝ) :
    HasDerivAt (relative G H)
      (Complex.I • (star (propagator G t) * (H-G) * propagator H t)) t := by
  have du (X : A) : HasDerivAt (propagator X) (Complex.I • X * propagator X t) t :=
    hasDerivAt_exp_smul_const' (Complex.I • X) t
  convert (du G).star.mul (du H) using 1
  · rfl
  simp only [star_mul, star_smul, Complex.star_def, Complex.conj_I, hG.star_eq,
    neg_smul, neg_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, sub_mul,
    mul_sub, smul_sub]
  abel

private theorem relative_orbit_deriv (hG : IsSelfAdjoint G) (hH : IsSelfAdjoint H)
    (X : A) (t : ℝ) :
    HasDerivAt (fun u => relative G H u * X * star (relative G H u))
      (Complex.I • (star (propagator G t) *
        ((H-G) * orbit H X t - orbit H X t * (H-G)) * propagator G t)) t := by
  have d := relative_deriv hG H t
  convert (d.mul_const X).mul d.star using 1
  simp only [relative, orbit, mixedOrbit, star_mul, star_star, star_smul, star_sub,
    hH.star_eq, hG.star_eq, Complex.star_def, Complex.conj_I, neg_smul, mul_neg,
    mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, smul_sub, mul_assoc]
  abel

private theorem relative_orbit_norm (hG : IsSelfAdjoint G) (H X : A) (t : ℝ) :
    ‖relative G H t * X * star (relative G H t) - X‖ =
    ‖orbit H X t - orbit G X t‖ := by
  let U := propagator G t
  have hu := propagator_unitary hG t
  have he : U * relative G H t = propagator H t := by
    rw [relative, ← mul_assoc, show U * star (propagator G t) = 1 from
      (Unitary.mem_iff.mp hu).2, one_mul]
  rw [← CStarRing.norm_mem_unitary_mul _ hu,
      ← CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hu),
      mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, he, mul_assoc _ (star _), ← star_mul, he]
  rfl

/-- A bound on the commutator with the removed interactions suffices
for comparing the two dynamics. -/
theorem compare_orbit (hG : IsSelfAdjoint G) (hH : IsSelfAdjoint H)
    (X : A) (hC : 0 ≤ C)
    (hb : ∀ u, ‖(H-G) * orbit H X u - orbit H X u * (H-G)‖ ≤
      8 * C * Real.exp (8 * |u|)) (t : ℝ) :
    ‖orbit G X t - orbit H X t‖ ≤ C * Real.exp (8 * |t|) := by
  have h := exp_bound hC (relative_orbit_deriv hG hH X) (fun u => by
    have hu := propagator_unitary hG u
    rw [norm_smul, Complex.norm_I, one_mul, CStarRing.norm_mul_mem_unitary _ hu,
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hu)]
    exact hb u) t
  rw [norm_sub_rev, ← relative_orbit_norm hG]
  simpa only [relative_zero, one_mul, star_one, mul_one] using h

theorem propagator_neg (hG : IsSelfAdjoint G) (t : ℝ) :
    propagator G (-t) = star (propagator G t) := by
  rw [star_propagator hG, propagator, neg_smul, smul_neg]

private theorem relative_contact_deriv (hG : IsSelfAdjoint G) (E : A) (t : ℝ) :
    HasDerivAt (relative G (G-E))
      (-Complex.I • (orbit G E (-t) * relative G (G-E) t)) t := by
  have hu := (Unitary.mem_iff.mp (propagator_unitary hG t)).2
  convert relative_deriv hG (G-E) t using 1
  rw [orbit, mixedOrbit, propagator_neg hG, star_star, relative,
    mul_assoc (star _ * E), ← mul_assoc (propagator G t), hu, one_mul,
    sub_right_comm G E G, sub_self, zero_sub, mul_neg, neg_mul, smul_neg, neg_smul]

private theorem product_deriv {E F : A}
    (hG : IsSelfAdjoint G) (hH : IsSelfAdjoint H) (hE : IsSelfAdjoint E) (t : ℝ) :
    HasDerivAt (fun u => star (relative G (G-E) u) * relative H (H-F) u)
      (Complex.I • (star (relative G (G-E) t) *
        (orbit G E (-t) - orbit H F (-t)) * relative H (H-F) t)) t := by
  have hs : star (orbit G E (-t)) = orbit G E (-t) := by
    simp only [orbit, mixedOrbit, star_mul, star_star, hE.star_eq, mul_assoc]
  convert (relative_contact_deriv hG E t).star.mul (relative_contact_deriv hH F t) using 1
  simp only [star_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg, star_mul,
    hs, neg_smul, mul_neg, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc,
    smul_sub]
  rw [sub_eq_add_neg]

/-- Compare the interaction pictures when the same local bond is
removed from two different systems. -/
theorem compare_relative {E F : A} (hG : IsSelfAdjoint G) (hH : IsSelfAdjoint H)
    (hE : IsSelfAdjoint E) (hF : IsSelfAdjoint F) (hC : 0 ≤ C)
    (hb : ∀ u, ‖orbit G E u - orbit H F u‖ ≤ 8 * C * Real.exp (8 * |u|)) (t : ℝ) :
    ‖relative G (G-E) t - relative H (H-F) t‖ ≤ C * Real.exp (8 * |t|) := by
  have hu := relative_unitary hG (hG.sub hE)
  have hv := relative_unitary hH (hH.sub hF)
  have h := exp_bound hC (product_deriv (F := F) hG hH hE) (fun u => by
    rw [norm_smul, Complex.norm_I, one_mul, CStarRing.norm_mul_mem_unitary _ (hv u),
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hu u))]
    simpa only [abs_neg] using hb (-u)) t
  rw [← CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hu t)), mul_sub,
    (Unitary.mem_iff.mp (hu t)).1, norm_sub_rev]
  simpa only [relative_zero, star_one, mul_one] using h

end Mbl.Heisenberg.Locality
