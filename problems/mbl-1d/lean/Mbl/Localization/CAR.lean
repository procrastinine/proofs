module

public import Mbl.Memory.Sign

/-!
# Spin observables from fermionic modes

A family of annihilation operators satisfying the canonical
anticommutation relations defines one commuting spin per mode. The
proof works in any unital C*-algebra. All norm bounds are independent
of the size of the representation.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix

variable {I B : Type*} [DecidableEq I] [CStarAlgebra B]

/-- The canonical anticommutation relations for a finite or infinite
family of annihilation operators. -/
structure CAR (I B : Type*) [DecidableEq I] [CStarAlgebra B] where
  c : I → B
  anti : ∀ i j, c i * c j + c j * c i = 0
  mixed : ∀ i j, c i * star (c j) + star (c j) * c i = if i = j then 1 else 0

/-- Occupation operator associated to an annihilation operator. -/
def occupation (a : B) : B := star a * a

/-- Spin with value +1 in the occupied state. -/
def charge (a : B) : B := occupation a + occupation a - 1

theorem occupation_selfAdjoint (a : B) : IsSelfAdjoint (occupation a) := by
  simp only [IsSelfAdjoint, occupation, star_mul, star_star]

theorem charge_selfAdjoint (a : B) : IsSelfAdjoint (charge a) :=
  ((occupation_selfAdjoint a).add (occupation_selfAdjoint a)).sub (star_one B)

theorem occupation_distance {a b : B} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖occupation a - occupation b‖ ≤ 2 * ‖a - b‖ := by
  have hid : occupation a - occupation b = star a * (a - b) + star (a - b) * b := by
    rw [mul_sub, star_sub, sub_mul, occupation, occupation]
    abel
  rw [hid, two_mul]
  refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_)
    ((norm_mul_le _ _).trans ?_))
  · rw [norm_star]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ha (norm_nonneg (a - b))
  · rw [norm_star]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hb (norm_nonneg (a - b))

theorem charge_distance {a b : B} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖charge a - charge b‖ ≤ 4 * ‖a - b‖ := by
  rw [charge, charge, sub_sub_sub_cancel_right, add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add (occupation_distance ha hb)
    (occupation_distance ha hb)).trans_eq (by ring))

namespace CAR

variable (F : CAR I B)

theorem square_zero (i : I) : F.c i * F.c i = 0 := by
  have h : (2 : ℝ) • (F.c i * F.c i) = 0 := by rw [two_smul, F.anti]
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

theorem mixed_self (i : I) : F.c i * star (F.c i) + occupation (F.c i) = 1 := by
  simpa only [ite_true, occupation] using F.mixed i i

theorem occupation_sq (i : I) :
    occupation (F.c i) * occupation (F.c i) = occupation (F.c i) := by
  have h : F.c i * star (F.c i) = 1 - star (F.c i) * F.c i :=
    eq_sub_of_add_eq (F.mixed_self i)
  rw [occupation, mul_assoc, ← mul_assoc (F.c i), h, sub_mul, mul_assoc, F.square_zero,
    mul_zero, sub_zero, one_mul]

theorem charge_sq (i : I) : charge (F.c i) * charge (F.c i) = 1 := by
  rw [charge, sub_mul, mul_sub, add_mul, mul_add, F.occupation_sq]
  noncomm_ring

theorem norm_le_one (i : I) : ‖F.c i‖ ≤ 1 := by
  have h := @CStarRing.norm_star_mul_self B _ _ _ (occupation (F.c i))
  rw [(occupation_selfAdjoint _).star_eq, F.occupation_sq] at h
  have ht : ‖occupation (F.c i)‖ ≤ 1 := by nlinarith
  rw [occupation, CStarRing.norm_star_mul_self] at ht
  nlinarith

/-- The commutator with a quadratic monomial vanishes unless the
annihilation operator and the creation operator have the same index. -/
theorem quadratic (k i j : I) :
    F.c k * (star (F.c i) * F.c j) - star (F.c i) * F.c j * F.c k =
      if k = i then F.c j else 0 := by
  have ha := eq_neg_of_add_eq_zero_left (F.anti j k)
  rw [← mul_assoc, mul_assoc (star (F.c i)), ha, mul_neg, sub_neg_eq_add,
    ← mul_assoc, ← add_mul, F.mixed]
  split <;> simp

theorem occupation_commute (i j : I) : Commute (occupation (F.c i)) (occupation (F.c j)) := by
  by_cases h : i = j
  · rw [h]
  have hc : Commute (F.c i) (occupation (F.c j)) :=
    sub_eq_zero.mp ((F.quadratic i j j).trans (by simp [h]))
  have hs := hc.star_star
  rw [(occupation_selfAdjoint _).star_eq] at hs
  exact hs.mul_left hc

theorem charge_commute (i j : I) : Commute (charge (F.c i)) (charge (F.c j)) := by
  have h := F.occupation_commute i j
  have h' := (h.add_left h).sub_left (Commute.one_left _)
  exact (h'.add_right h').sub_right (Commute.one_right _)

end CAR

open scoped Matrix.Norms.L2Operator

/-- Every signed occupation in a finite matrix representation has equal
positive and negative multiplicities, by cyclicity of trace. -/
theorem CAR.charge_trace {κ : Type*} [Fintype κ] [DecidableEq κ]
    (F : CAR I (Matrix κ κ ℂ)) (i : I) : trace (charge (F.c i)) = 0 := by
  have h := congrArg Matrix.trace (F.mixed_self i)
  rw [Matrix.trace_add, Matrix.trace_mul_comm] at h
  rw [charge, Matrix.trace_sub, Matrix.trace_add]
  exact sub_eq_zero.mpr h

end Mbl.Localization
