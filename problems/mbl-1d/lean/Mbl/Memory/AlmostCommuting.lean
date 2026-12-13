module

public import Mbl.Memory.Protection

/-!
# Dynamical separation by an almost commuting split

Let the total Hamiltonian be a sum of two self-adjoint operators. Each
observable commutes with the opposite part and the two parts need only
approximately commute. A product formula controls propagation by their
commutator alone, without either operator norm. This permits systems of
arbitrary strength to be attached to the ends of a weakly transmitting
interval.
-/

@[expose] public section

noncomputable section

namespace Mbl.Memory

open NormedSpace

variable {A : Type*} [CStarAlgebra A] {K B X Y : A}

/-- Difference between the exact propagator and a split product, in
the frame of the exact propagator. -/
def splitPath (K B : A) (t : ℝ) :=
  star (propagator (K + B) t) * propagator K t * propagator B t

theorem splitPath_deriv (h : IsSelfAdjoint (K + B)) (t : ℝ) :
    HasDerivAt (splitPath K B)
      (star (propagator (K + B) t) *
        (Complex.I • (propagator K t * B - B * propagator K t)) * propagator B t) t := by
  have dh : HasDerivAt (fun u => star (propagator (K + B) u))
      (star (propagator (K + B) t) * (-(Complex.I • (K + B)))) t := by
    simp only [star_propagator h]
    exact hasDerivAt_exp_smul_const (-(Complex.I • (K + B))) t
  have dk : HasDerivAt (propagator K) ((Complex.I • K) * propagator K t) t :=
    hasDerivAt_exp_smul_const' (Complex.I • K) t
  have db : HasDerivAt (propagator B) ((Complex.I • B) * propagator B t) t :=
    hasDerivAt_exp_smul_const' (Complex.I • B) t
  unfold splitPath
  convert (dh.mul dk).mul db using 1
  simp only [Pi.mul_apply, mul_assoc, smul_add, smul_sub, add_mul, mul_add, sub_mul, mul_sub,
    smul_mul_assoc, mul_smul_comm, mul_neg, neg_mul]
  abel

/-- The noncommuting product formula has a quadratic time cost.
The coefficient is independent of the norms of the two Hamiltonians. -/
theorem split_propagator (hk : IsSelfAdjoint K) (hb : IsSelfAdjoint B) (t : ℝ) :
    ‖propagator (K + B) t - propagator K t * propagator B t‖ ≤
      t ^ 2 * ‖K * B - B * K‖ := by
  let D (s : ℝ) := star (propagator (K + B) s) *
    (Complex.I • (propagator K s * B - B * propagator K s)) * propagator B s
  have h := hk.add hb
  have hbound (s : ℝ) (hs : s ∈ Set.Icc (-|t|) |t|) :
      ‖D s‖ ≤ |t| * ‖K * B - B * K‖ := by
    unfold D
    rw [CStarRing.norm_mul_mem_unitary _ (propagator_unitary hb s),
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (propagator_unitary h s)),
      norm_smul, Complex.norm_I, one_mul]
    have hm := orbit_motion hk B s
    rw [orbit, mixedOrbit, ← CStarRing.norm_mul_mem_unitary _ (propagator_unitary hk s),
      sub_mul, mul_assoc, (Unitary.mem_iff.mp (propagator_unitary hk s)).1, mul_one] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right (abs_le.mpr hs) (norm_nonneg _))
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.Icc (-|t|) |t|) (f := splitPath K B) (f' := D)
    (fun s _ => (splitPath_deriv h s).hasDerivWithinAt) hbound (convex_Icc _ _)
    (abs_le.mp (show |(0 : ℝ)| ≤ |t| by simp))
    (abs_le.mp (le_refl |t|))
  have hz : splitPath K B 0 = 1 := by simp [splitPath]
  rw [hz, sub_zero, Real.norm_eq_abs,
    ← CStarRing.norm_mem_unitary_mul _ (propagator_unitary h t), mul_sub,
    splitPath, ← mul_assoc, ← mul_assoc, (Unitary.mem_iff.mp (propagator_unitary h t)).2,
    one_mul, mul_one, norm_sub_rev] at he
  exact he.trans_eq (by rw [mul_right_comm, abs_mul_abs_self, sq])

/-- Distance between two conjugations by unitaries. -/
theorem conjugation_distance {U V : A} (hu : U ∈ unitary A) (hv : V ∈ unitary A) (X : A) :
    ‖U * X * star U - V * X * star V‖ ≤ 2 * ‖U - V‖ * ‖X‖ := by
  have he : U * X * star U - V * X * star V =
      (U - V) * X * star U + V * (X * star (U - V)) := by
    rw [star_sub]
    noncomm_ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hu),
    CStarRing.norm_mem_unitary_mul _ hv]
  refine (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_
  rw [norm_star]
  linarith

theorem split_motion (hk : IsSelfAdjoint K) (hb : IsSelfAdjoint B)
    (hbx : Commute B X) (t : ℝ) :
    ‖orbit (K + B) X t - orbit K X t‖ ≤ 2 * t ^ 2 * ‖K * B - B * K‖ * ‖X‖ := by
  have he := conjugation_distance (propagator_unitary (hk.add hb) t)
    (mul_mem (propagator_unitary hk t) (propagator_unitary hb t)) X
  have hw : propagator K t * propagator B t * X * star (propagator K t * propagator B t) =
      orbit K X t := by
    have hx : propagator B t * X * star (propagator B t) = X := orbit_eq_of_commute hb hbx t
    rw [star_mul, mul_assoc (propagator K t), ← mul_assoc _ (star (propagator B t)),
      mul_assoc (propagator K t) _ (star (propagator B t)), hx]
    rfl
  rw [hw] at he
  refine he.trans ?_
  rw [mul_assoc 2 (t ^ 2)]
  gcongr
  exact split_propagator hk hb t

/-- The signal between two commuting observables is controlled by the
commutator of the Hamiltonian halves. Neither half needs a norm bound. -/
theorem almost_commuting_signal (hk : IsSelfAdjoint K) (hb : IsSelfAdjoint B)
    (hxy : Commute X Y) (hky : Commute K Y) (hbx : Commute B X) (t : ℝ) :
    ‖orbit (K + B) X t * Y - Y * orbit (K + B) X t‖ ≤
      4 * t ^ 2 * ‖K * B - B * K‖ * ‖X‖ * ‖Y‖ := by
  have hc : Commute (orbit K X t) Y := by
    have he := congrArg (orbit K · t) hxy.eq
    rw [orbit_mul hk, orbit_mul hk, orbit_eq_of_commute hk hky] at he
    exact he
  have he : orbit (K + B) X t * Y - Y * orbit (K + B) X t =
      (orbit (K + B) X t - orbit K X t) * Y - Y * (orbit (K + B) X t - orbit K X t) := by
    rw [sub_mul, mul_sub, hc.eq]
    abel
  rw [he]
  refine (commutator_le _ _).trans ?_
  have h := mul_le_mul_of_nonneg_right (split_motion hk hb hbx t) (norm_nonneg Y)
  linarith

end Mbl.Memory
