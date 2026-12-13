module

public import Quench.Three.Fusion.Germs

/-!
# Neighbor products at zeros of the microscopic fields

At a zero of B one of the two entire rows in the product formula
for Y vanishes. At zeros of the other fields the shifted identities
for Z and C apply directly. This proves both orientations of the
zero rule on a neighborhood of the central contour.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Contour Inversion Complex

namespace Level

variable {n : ℕ} (L : Level n) (β : Bulk ell) {t s : ℂ}

theorem B_zero (h : L.B β t = 0) : L.V (t+1/2) = 0 :=
  (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero _ (P_ne β _))

theorem drive_zero_rule (hn : 0 < n) (h : t.im ≠ 0)
    (hv : L.B β (t-1/2) = 0 ∨ L.B β (t+1/2) = 0) :
    -(drive n t * L.z t) = 1 := by
  have h₀ : L.V t * L.V (t+1) = 0 := by
    rcases hv with hm | hp
    · have he := L.B_zero β hm
      rw [sub_add_cancel] at he
      exact mul_eq_zero_of_left he _
    have he := L.B_zero β hp
    rw [show t+1/2+1/2 = t+1 by ring] at he
    exact mul_eq_zero_of_right _ he
  have hy := L.y_pair h
  rw [h₀,zero_div,L.first hn h,← scale_tan] at hy
  exact (eq_neg_of_add_eq_zero_left hy).symm

theorem neighbor_rule (hn : 0 < n) (ht : L.Good β t)
    (i : Fin 4) (hi : i ∈ active)
    (hv : L.field β i (t-1/2) = 0 ∨ L.field β i (t+1/2) = 0) :
    chain.product (L.field β) i t = 1 := by
  change (L.recurrence β).X i t = _
  rw [congrFun (L.recurrence_X β t) i]
  have hw := ht.width
  fin_cases i <;> simp [active] at hi
  · exact L.drive_zero_rule β hn ht.off hv
  · change -L.z (t-1/2) = 0 ∨ -L.z (t+1/2) = 0 at hv
    simp only [neg_eq_zero] at hv
    have hz := L.second hn ht.off
    rw [mul_eq_zero.mpr hv,← ht.pair] at hz
    exact (eq_neg_of_add_eq_zero_left hz.symm).symm
  · change -L.C β (t-1/2) = 0 ∨ -L.C β (t+1/2) = 0 at hv
    simp only [neg_eq_zero] at hv
    have hc := L.C_shift β (t := t) (by linarith)
    rw [mul_eq_zero.mpr hv] at hc
    exact (eq_neg_of_add_eq_zero_left hc.symm).symm

theorem active_of_zero (ht : L.Good β t) {i : Fin 4} (hv : L.field β i t = 0) :
    i ∈ active := by
  fin_cases i
  · exact (mul_ne_zero (parityFactor_ne n) (pow_ne_zero _ ht.nonzero) hv).elim
  all_goals decide

variable {U : Set ℂ}

theorem zero_left (hn : 0 < n)
    (h : ∀ t ∈ U, L.Good β t ∧ L.Good β (t+1/2)) :
    chain.ZeroRule U (L.field β) (L.recurrence β).minus := by
  intro i t ht hv
  exact L.neighbor_rule β hn (h t ht).2 i (L.active_of_zero β (h t ht).1 hv)
    (.inl (by rw [add_sub_cancel_right]; exact hv))

theorem zero_right (hn : 0 < n)
    (h : ∀ t ∈ U, L.Good β t ∧ L.Good β (t+1/2)) :
    chain.ZeroRule U (L.recurrence β).minus (L.field β) := by
  intro i t ht hv
  exact L.neighbor_rule β hn (h t ht).1 i
    (L.active_of_zero β (h t ht).2 hv) (.inr hv)

end Level

end Quench.Potts.Three.Spectral
end
