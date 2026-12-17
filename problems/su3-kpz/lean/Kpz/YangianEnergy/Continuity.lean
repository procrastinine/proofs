import Kpz.YangianEnergy.Sites

/-!
# Continuity equations on a periodic chain

The local Reshetikhin identity determines a flux for the energy
current itself. The flux uses the two-site primitive and one more
nested commutator. Consequently both the total current and the
Hamiltonian are conserved, and weighted densities obey exact
discrete summation by parts.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Fin.NatCast

namespace Kpz.Yangian.Periodic

variable {L : ℕ} [NeZero L] {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma small_step {n : ℕ} (hn : 0 < n) (hL : n < L) (i : Fin L) : i + (n : Fin L) ≠ i := by
  intro h
  have e : (n : Fin L) = 0 := add_left_cancel (h.trans (add_zero i).symm)
  have he := congrArg Fin.val e
  rw [Fin.val_natCast, Nat.mod_eq_of_lt hL, Fin.val_zero] at he
  omega

lemma next_ne (hL : 4 ≤ L) (i : Fin L) : i + 1 ≠ i := by
  simpa only [Nat.cast_one] using small_step (n := 1) (by omega) (by omega) i

lemma next_two_ne (hL : 4 ≤ L) (i : Fin L) : i + 1 + 1 ≠ i := by
  simpa only [add_assoc, Nat.cast_ofNat, one_add_one_eq_two] using
    small_step (n := 2) (by omega) (by omega) i

lemma next_three_ne (hL : 4 ≤ L) (i : Fin L) : i + 1 + 1 + 1 ≠ i := by
  rw [show i + 1 + 1 + 1 = i + ((3 : ℕ) : Fin L) by
    rw [show (3 : ℕ) = 2 + 1 by rfl, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      ← one_add_one_eq_two]
    simp only [add_assoc]]
  exact small_step (by omega) (by omega) _

lemma prev_ne (hL : 4 ≤ L) (i : Fin L) : i - 1 ≠ i := by
  have h := next_ne hL (i-1)
  rw [sub_add_cancel] at h
  exact h.symm

lemma next_prev_ne (hL : 4 ≤ L) (i : Fin L) : i + 1 ≠ i - 1 := by
  have h := next_two_ne hL (i-1)
  rwa [sub_add_cancel] at h

/-- The local input to energy transport. Indices label the left
endpoints of the bonds. -/
structure Identities (A Y : Fin L → Mat ι) : Prop where
  away : ∀ i j, j ≠ i - 1 → j ≠ i → j ≠ i + 1 → Commute (A j) (A i)
  difference : ∀ i, adM (A (i-1) + A i) (adM (A (i-1)) (A i)) = Y i - Y (i-1)

variable (A Y : Fin L → Mat ι)

def bracket (i : Fin L) := adM (A (i-1)) (A i)

def current (i : Fin L) := Complex.I • bracket A i

def flux (i : Fin L) := Y i + adM (A (i+1)) (bracket A i)

variable {A Y}

namespace Identities

variable (hL : 4 ≤ L) (h : Identities A Y)

include hL h

lemma separated (i : Fin L) : Commute (A (i-1)) (A (i+1)) := by
  apply h.away
  · rw [add_sub_cancel_right]
    exact prev_ne hL _
  · exact (next_prev_ne hL i).symm
  · have he := next_three_ne hL (i-1)
    rw [sub_add_cancel] at he
    exact he.symm

lemma interaction (i j : Fin L) :
    adM (A i) (A j) =
      (if j = i+1 then bracket A (i+1) else 0) -
      (if j = i-1 then bracket A i else 0) := by
  by_cases hp : j = i + 1
  · subst j
    rw [ite_eq_left rfl, ite_eq_right (next_prev_ne hL i), sub_zero, bracket, add_sub_cancel_right]
  rw [ite_eq_right hp]
  by_cases hm : j = i - 1
  · subst j
    rw [ite_eq_left rfl, zero_sub, bracket, ad_skew]
  rw [ite_eq_right hm, sub_zero]
  by_cases hi : j = i
  · subst j
    exact ad_eq_zero rfl
  exact ad_eq_zero (h.away _ _ hm hi hp).symm.eq

lemma energy (i : Fin L) :
    adM (∑ j, A j) (A i) = bracket A i - bracket A (i+1) := by
  rw [ad_skew, map_sum]
  simp only [h.interaction hL, Finset.sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte, neg_sub]

/-- The current of the energy current is explicit. -/
theorem energy_current (i : Fin L) :
    adM (∑ j, A j) (bracket A i) = flux A Y i - flux A Y (i-1) := by
  have he : adM (A (i-1)) (bracket A (i+1)) = -adM (A (i+1)) (bracket A i) := by
    rw [bracket, add_sub_cancel_right, ad_skew (A i) (A (i+1)), map_neg, ad_comm (h.separated hL i).eq]
    rfl
  have hd : adM (A (i-1)) (bracket A i) + adM (A i) (bracket A i) = Y i - Y (i-1) := by
    rw [← h.difference i]
    simp only [bracket, ad_apply, add_mul, mul_add]
    abel
  rw [show bracket A i = adM (A (i-1)) (A i) from rfl, ← sub_add_cancel
    (adM (∑ j, A j) (adM (A (i-1)) (A i)))
    (adM (A (i-1)) (adM (∑ j, A j) (A i))),
    ← ad_bracket, h.energy hL, h.energy hL, sub_add_cancel, ad_skew, map_sub, map_sub, he,
    flux, flux, sub_add_cancel]
  linear_combination (norm := abel) hd

lemma continuity (i : Fin L) :
    Complex.I • adM (∑ j, A j) (A i) = current A i - current A (i+1) := by
  rw [h.energy hL, smul_sub, current, current]

lemma current_continuity (i : Fin L) :
    Complex.I • adM (∑ j, A j) (current A i) = flux A Y (i-1) - flux A Y i := by
  rw [current, map_smul, h.energy_current hL, smul_smul, Complex.I_mul_I, neg_one_smul, neg_sub]

theorem conserved : Commute (∑ i, A i) (∑ i, current A i) := by
  apply sub_eq_zero.mp
  rw [← ad_apply, map_sum]
  simp only [current, map_smul, h.energy_current hL, ← Finset.smul_sum, Finset.sum_sub_distrib]
  have hs : ∑ i, flux A Y (i-1) = ∑ i, flux A Y i := Equiv.sum_comp (Equiv.subRight 1) _
  rw [hs, sub_self, smul_zero]
theorem weighted_energy (f : Fin L → ℂ) :
    Complex.I • adM (∑ i, A i) (∑ i, f i • A i) =
      ∑ i, (f i - f (i-1)) • current A i := by
  rw [map_sum, Finset.smul_sum]
  have hs : ∑ i, f i • current A (i+1) = ∑ i, f (i-1) • current A i := by
    refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun i => ?_
    change _ = f (i+1-1) • current A (i+1)
    rw [add_sub_cancel_right]
  simp only [map_smul, smul_comm Complex.I, h.continuity hL, smul_sub, sub_smul,
    Finset.sum_sub_distrib, hs]

theorem weighted_current (f : Fin L → ℂ) :
    Complex.I • adM (∑ i, A i) (∑ i, f i • current A i) =
      ∑ i, (f (i+1) - f i) • flux A Y i := by
  rw [map_sum, Finset.smul_sum]
  have hs : ∑ i, f i • flux A Y (i-1) = ∑ i, f (i+1) • flux A Y i := by
    refine Fintype.sum_equiv (Equiv.subRight 1) _ _ fun i => ?_
    change _ = f (i-1+1) • flux A Y (i-1)
    rw [sub_add_cancel]
  simp only [map_smul, smul_comm Complex.I, h.current_continuity hL, smul_sub, sub_smul,
    Finset.sum_sub_distrib, hs]

end Identities

end Kpz.Yangian.Periodic
