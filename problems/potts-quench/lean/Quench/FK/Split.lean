module

public import Quench.FK.Bond

/-!
# An operator inserted at split sites

In the numerator, the two sides of each cut carry separate colours.
The partition function in the denominator glues the cuts together.
These conventions give the multiplicity factor and the opposite
connectivity tests of a spatial bond and a transverse insertion.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Potts
variable {V E C I : Type*}

theorem components_antitone [Finite V] : Antitone (components (V := V)) := by
  intro r s h
  refine Nat.card_le_card_of_surjective (Setoid.map_of_le h) ?_
  intro y
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
  exact ⟨Quotient.mk r x, rfl⟩

variable [Fintype V] [DecidableEq V] [Fintype C] [Nonempty C]

def splitTest (r s : Setoid V) (f : (V → C) → ℝ) : ℝ :=
  colourSum r f / q C ^ components (r ⊔ s)

theorem split_factor (r s : Setoid V) (f : (V → C) → ℝ) :
    splitTest r s f = q C ^ (components r - components (r ⊔ s)) * colourMean r f := by
  have hq : q C ≠ 0 := by simp [q, Fintype.card_ne_zero]
  rw [splitTest, ← colour_mean_eq r f, div_eq_iff (pow_ne_zero _ hq),
    mul_right_comm, ← pow_add, Nat.sub_add_cancel (components_antitone le_sup_left)]

theorem split_bound (r : Setoid V) (p : I → V × V) (S : Finset I)
    {f : (V → C) → ℝ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ c, |f c| ≤ M) :
    |splitTest r (links p S) f| ≤ q C ^ S.card * M := by
  have hq : 1 ≤ q C := by unfold q; exact_mod_cast Fintype.card_pos
  have hq' := one_pos.trans_le hq
  rw [splitTest, abs_div, abs_of_pos (pow_pos hq' _), div_le_iff₀ (pow_pos hq' _),
    mul_right_comm, ← pow_add, add_comm S.card]
  exact (colour_sum_le r h).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq (drop_many r p S)) hM)

variable [DecidableEq C]

omit [Nonempty C] in
theorem equal_sum (r : Setoid V) (a : V × V) :
    colourSum r (fun c : V → C => δ (c a.1) (c a.2)) = q C ^ components (r ⊔ wire a) := by
  rw [← colour_count, colour_append]
  simp [δ, wire_ker]

theorem transverse_test (r : Setoid V) (a : V × V) :
    splitTest r (wire a) (fun c : V → C => 1 - δ (c a.1) (c a.2)) =
      (q C - 1) * (1 - linked r a) := by
  have hq : q C ≠ 0 := by simp [q, Fintype.card_ne_zero]
  rw [splitTest, colour_sum_sub, colour_count, equal_sum, div_eq_iff (pow_ne_zero _ hq)]
  by_cases h : r a.1 a.2
  · rw [sup_eq_left.mpr (wire_le.mpr h)]
    simp [linked, h]
  · rw [← merge_components r a h, pow_succ, show linked r a = 0 by simp [linked, h]]
    ring

theorem spatial_test (r : Setoid V) (a : V × V) :
    splitTest r ⊥ (fun c : V → C => q C * δ (c a.1) (c a.2) - 1) =
      (q C - 1) * linked r a := by
  have hq : q C ≠ 0 := by simp [q, Fintype.card_ne_zero]
  rw [splitTest, sup_bot_eq, colour_sum_sub, colour_sum_mul, colour_count, equal_sum,
    div_eq_iff (pow_ne_zero _ hq)]
  by_cases h : r a.1 a.2
  · rw [sup_eq_left.mpr (wire_le.mpr h), show linked r a = 1 by simp [linked, h]]
    ring
  · rw [← merge_components r a h, pow_succ, show linked r a = 0 by simp [linked, h]]
    ring

variable [Fintype I]

def cutValue (p : I → V × V) (Y : Matrix (I → C) (I → C) ℝ) (c : V → C) :=
  Y (fun i => c (p i).1) (fun i => c (p i).2)

omit [Fintype V] [DecidableEq V] [Fintype C] [Nonempty C] in
theorem cut_identity (p : I → V × V) (c : V → C) :
    cutValue p 1 c = if links p univ ≤ Setoid.ker c then 1 else 0 := by
  simp [cutValue, Matrix.one_apply, links_le, Setoid.ker_def, funext_iff]

theorem split_identity (r : Setoid V) (p : I → V × V) :
    splitTest r (links p univ) (cutValue (C := C) p 1) = 1 := by
  have hq : q C ≠ 0 := by simp [q, Fintype.card_ne_zero]
  have he := colour_append r (links p univ) (fun _ : V → C => 1)
  rw [colour_count] at he
  unfold splitTest
  simp only [show cutValue (C := C) p 1 =
      (fun c => if links p univ ≤ Setoid.ker c then 1 else 0) from funext (cut_identity _),
    ← he, div_self (pow_ne_zero _ hq)]

namespace Model

variable (P : Model V E) (r s : Setoid V) (T : Finset E)

/-- Normalized insertion in the spin model. -/
def insertion (f : (V → C) → ℝ) :=
  P.spinTotal r T f / P.spinTotal (r ⊔ s) T (fun _ : V → C => 1)

theorem insertion_eq (hq : P.q = Potts.q C) (f : (V → C) → ℝ) :
    P.insertion r s T f =
      P.mean (r ⊔ s) T (fun ω => splitTest (r ⊔ links P.ends ω) s f) := by
  have hq' : Potts.q C ≠ 0 := by simp [Potts.q, Fintype.card_ne_zero]
  rw [insertion, P.spin_partition _ _ hq, spin_total, mean]
  refine congrArg (· / P.Z (r ⊔ s) T) (sum_congr rfl fun ω _ => ?_)
  dsimp only [weight, splitTest]
  rw [sup_right_comm r s, hq, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hq')]

theorem matrix_insertion (hq : P.q = Potts.q C) (p : I → V × V)
    (Y : Matrix (I → C) (I → C) ℝ) :
    P.spinTotal r T (cutValue p Y) / P.spinTotal r T (cutValue (C := C) p 1) =
      P.mean (r ⊔ links p univ) T
        (fun ω => splitTest (r ⊔ links P.ends ω) (links p univ) (cutValue p Y)) := by
  have he : P.spinTotal r T (cutValue (C := C) p 1) =
      P.spinTotal (r ⊔ links p univ) T (fun _ : V → C => 1) := by
    rw [← impose]
    exact congrArg (P.spinTotal r T) (funext (cut_identity _))
  rw [he]
  exact P.insertion_eq r _ T hq _

end Model

end Quench.FK
