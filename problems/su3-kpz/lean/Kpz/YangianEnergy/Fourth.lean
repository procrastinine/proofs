import Kpz.YangianEnergy.Boost

/-!
# The fourth charge of a regular bond

The density is the flux for the action of the energy current on
the interaction. Its sum has the normalization of the next boost
of the Hamiltonian. The local boost identity gives conservation
without any assumptions on transfer matrices.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian.Periodic

variable {L : ℕ} [NeZero L] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A Y : Fin L → Mat ι)

/-- The four-site term on the right of the bond. -/
def outer (i : Fin L) : Mat ι := adM (A (i+1)) (bracket A i)

/-- The fourth density is supported on bonds i−2 through i+1. -/
def fourth (i : Fin L) : Mat ι :=
  outer A (i-1) + outer A i - Y (i-1) - adM (A (i-1)) (bracket A i)

variable {A Y}

namespace Identities

variable (hL : 4 ≤ L) (h : Identities A Y)

include hL h

lemma outer_right (i : Fin L) :
    adM (A i) (bracket A (i+1+1)) = -outer A (i+1) := by
  have hc : Commute (A i) (A (i+1+1)) := by
    simpa only [add_sub_cancel_right] using h.separated hL (i+1)
  rw [outer, bracket, bracket, add_sub_cancel_right, add_sub_cancel_right,
    ad_skew (A (i+1)) (A (i+1+1)), map_neg, ad_comm hc.eq]

omit hL in
lemma bracket_away (i j : Fin L) (hm : j ≠ i-1) (he : j ≠ i)
    (hp : j ≠ i+1) (hq : j ≠ i+1+1) : adM (A i) (bracket A j) = 0 := by
  have hc := h.away i (j-1) (fun hz => he (by simpa using congrArg (· + (1 : Fin L)) hz))
    (fun hz => hp (sub_eq_iff_eq_add.mp hz)) (fun hz => hq (sub_eq_iff_eq_add.mp hz))
  rw [bracket, ad_comm hc.symm.eq, ad_eq_zero (h.away i j hm he hp).symm.eq, map_zero]

lemma bracket_local (i j : Fin L) :
    adM (A i) (bracket A j) =
      (if j = i-1 then outer A (i-1) else 0) +
      (if j = i then adM (A i) (bracket A i) else 0) +
      (if j = i+1 then adM (A i) (bracket A (i+1)) else 0) -
      (if j = i+1+1 then outer A (i+1) else 0) := by
  have h₂ : i+1+1 ≠ i-1 := by
    have he := next_three_ne hL (i-1)
    rwa [sub_add_cancel] at he
  by_cases hm : j = i-1
  · subst j
    simp only [↓reduceIte, ite_eq_right (prev_ne hL i),
      ite_eq_right (next_prev_ne hL i).symm, ite_eq_right h₂.symm, add_zero, sub_zero,
      outer, sub_add_cancel]
  rw [ite_eq_right hm, zero_add]
  by_cases he : j = i
  · subst j
    rw [ite_eq_left rfl, ite_eq_right (next_ne hL i).symm, ite_eq_right (next_two_ne hL i).symm,
      add_zero, sub_zero]
  rw [ite_eq_right he, zero_add]
  by_cases hp : j = i+1
  · subst j
    rw [ite_eq_left rfl, ite_eq_right (next_ne hL (i+1)).symm, sub_zero]
  rw [ite_eq_right hp, zero_sub]
  by_cases hq : j = i+1+1
  · subst j
    rw [ite_eq_left rfl, h.outer_right hL]
  rw [ite_eq_right hq, neg_zero, h.bracket_away i j hm he hp hq]

lemma bracket_motion (i : Fin L) :
    adM (A i) (∑ j, bracket A j) = fourth A Y i - fourth A Y (i+1) := by
  rw [map_sum, Finset.sum_congr rfl (fun j _ => h.bracket_local hL i j)]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_ite_eq', mem_univ, ↓reduceIte, fourth, add_sub_cancel_right]
  have hd : adM (A (i-1)) (bracket A i) + adM (A i) (bracket A i) = Y i - Y (i-1) := by
    rw [← h.difference i]
    simp only [bracket, ad_apply, add_mul, mul_add]
    abel
  linear_combination (norm := abel) hd

theorem fourth_boost (ha : Band A A 1) (hy : Band A Y 1) :
    Boost A (∑ j, bracket A j) (fourth A Y) 3 := by
  have he : Band A (outer A) 2 := ha.next.ad ha.bracket
  exact ⟨h.bracket_motion hL, ((he.prev.add he.widen).sub hy.prev.widen).sub
    (ha.prev.ad ha.bracket).widen⟩

theorem fourth_current (ha : Band A A 1) (hy : Band A Y 1) (hh : ∀ i, (A i)ᴴ = A i)
    (hl : 12 ≤ L) (i : Fin L) :
    adM (∑ j, A j) (fourth A Y i) = adM (bracket A i) (∑ j, bracket A j) :=
  (h.fourth_boost hL ha hy).exchange (by omega) ha hh (h.energy hL) i

theorem fourth_conserved (ha : Band A A 1) (hy : Band A Y 1) (hh : ∀ i, (A i)ᴴ = A i)
    (hl : 12 ≤ L) : Commute (∑ i, A i) (∑ i, fourth A Y i) := by
  apply sub_eq_zero.mp
  rw [← ad_apply, (h.fourth_boost hL ha hy).sum_exchange (by omega) ha hh (h.energy hL)]
  exact ad_eq_zero rfl

end Identities

lemma fourth_star (ha : ∀ i, (A i)ᴴ = A i) (hy : ∀ i, (Y i)ᴴ = Y i) (i : Fin L) :
    (fourth A Y i)ᴴ = fourth A Y i := by
  have he (k j : Fin L) : (adM (A k) (bracket A j))ᴴ = adM (A k) (bracket A j) := by
    rw [ad_apply, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, bracket_star ha,
      ha, neg_mul, mul_neg, neg_sub_neg]
  simp only [fourth, outer, conjTranspose_add, conjTranspose_sub, he, hy]

lemma fourth_comm {M : Mat ι} (hc : ∀ i, Commute (A i) M)
    (hy : ∀ i, Commute (Y i) M) (i : Fin L) : Commute (fourth A Y i) M := by
  have he (k j : Fin L) : Commute (adM (A k) (bracket A j)) M := by
    symm
    exact commute_ad (hc k).symm.eq (commute_ad (hc _).symm.eq (hc _).symm.eq)
  exact (((he _ _).add_left (he _ _)).sub_left (hy _)).sub_left (he _ _)

end Kpz.Yangian.Periodic

namespace Kpz.Yangian

open Periodic

variable {N d L : ℕ} [NeZero L] {G : LieAlg N} {V : Rep G (Fin d)} {h Y : Two d}

/-- The boost of the energy current. -/
def Periodic.fourthCharge (hL : 4 ≤ L) (h Y : Two d) :=
  ∑ i, fourth (link hL h) (link hL Y) i

theorem Reshetikhin.fourth (hr : Reshetikhin h Y) (hL : 4 ≤ L) (hl : 12 ≤ L)
    (hh : hᴴ = h) : Commute (hamiltonian hL h) (fourthCharge hL h Y) :=
  (hr.periodic hL).fourth_conserved hL (link_band hL h h) (link_band hL h Y) (link_star hL hh) hl

lemma Periodic.fourthCharge_star (hL : 4 ≤ L) (hh : hᴴ = h) (hy : Yᴴ = Y) :
    (fourthCharge hL h Y)ᴴ = fourthCharge hL h Y := by
  rw [fourthCharge, conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => fourth_star (link_star hL hh) (link_star hL hy) i

lemma Periodic.fourthCharge_charge (hL : 4 ≤ L) {q : One d}
    (hi : Commute h (total q)) (hy : Commute Y (total q)) :
    Commute (fourthCharge hL h Y) (∑ i, Kpz.Lax.loc i q) :=
  Commute.sum_left _ _ _ fun i _ =>
    fourth_comm (fun _ => pair_charge _ hi) (fun _ => pair_charge _ hy) i

lemma Periodic.fourthCharge_group (hL : 4 ≤ L) (hi : Invariant V h) (hy : Invariant V Y)
    (γ : FreeGroup (Fin N → ℝ)) :
    Commute (fourthCharge hL h Y) (Kpz.CurrentBound.tp (V.grp γ)) :=
  Commute.sum_left _ _ _ fun i _ => fourth_comm (fun _ => pair_tp _ (hi.tensor_group γ))
    (fun _ => pair_tp _ (hy.tensor_group γ)) i

theorem RationalSquare.fourth [NeZero d] (Q : RationalSquare V) (hL : 4 ≤ L)
    (hl : 12 ≤ L) {v : Fin N → ℝ} {σ : ℝ} (hv : v ≠ 0) (hi : Invariant V h)
    (hh : hᴴ = h) (ht : Test V h σ (V.act v)) :
    Commute (hamiltonian hL h) (fourthCharge hL h (((σ / 2 : ℝ) : ℂ) ^ 3 • Q.S.bond Q.cubic)) :=
  (Q.reshetikhin_of_test hv hi hh ht).fourth hL hl hh

end Kpz.Yangian
