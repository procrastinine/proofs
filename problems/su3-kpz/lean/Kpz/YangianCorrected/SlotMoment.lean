import Kpz.YangianCorrected.ProjectedLog
import Kpz.YangianCorrected.InitialCoefficients

/-!
# Shift cancellation and the first two moments of projected slots
-/

noncomputable section
namespace Kpz.Yangian.Corrected.Symmetric

open PowerSeries Fundamental Kpz.Lax

variable {s : ℕ} {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
variable {q j : Triple A} {M : ℕ → Block A}

open Conjugation Finset
namespace Slots

variable {D : Type*} [Ring D] [Algebra ℂ D]
    {κ : B →ₗ[ℂ] D} {E : B} {R : Slots A B s}

def put (R : Slots A B s) (i : Fin s) := atSlot R.physical (R.U i) (R.commute i)

theorem swap_put (R : Slots A B s) {i k : Fin s} (hi : i ≠ k) (a : Block A) :
    R.swap i k * R.put i a = R.put k a * R.swap i k :=
  swap_slot _ _ (R.separate i k hi) _

theorem put_swap (R : Slots A B s) {i k : Fin s} (hi : i ≠ k) (a : Block A) :
    R.swap i k * R.put k a = R.put i a * R.swap i k := by
  have hv : R.swap i k * R.swap i k = 1 := swap_mul_swap (R.separate i k hi)
  calc
    _ = R.swap i k * (R.put k a * R.swap i k) * R.swap i k := by
        rw [mul_assoc,mul_assoc,hv,mul_one]
    _ = _ := by rw [← R.swap_put hi,← mul_assoc,hv,one_mul]

lemma Projects.transfer (h : R.Projects E) (hk : Corner κ E) {i k : Fin s} (hi : i ≠ k)
    {X Y : B} (he : R.swap i k * X = Y * R.swap i k) : κ X = κ Y := by
  calc
    _ = κ (E * (R.swap i k * X)) := by rw [← mul_assoc,(h.ends i k hi).1,hk.left]
    _ = _ := by rw [he,hk.left,← hk.right (Y * _),mul_assoc,(h.ends i k hi).2,hk.right]

theorem Projects.common (h : R.Projects E) (hk : Corner κ E) (i k : Fin s) (a : Block A) :
    κ (R.put i a) = κ (R.put k a) := by
  by_cases h' : i = k
  · rw [h']
  exact h.transfer hk h' (R.swap_put h' a)

theorem Projects.pair (h : R.Projects E) (hk : Corner κ E) (i k : Fin s) (a : Block A) :
    κ (R.put i a * R.put k a) = κ (R.put k a * R.put i a) := by
  by_cases h' : i = k
  · rw [h']
  apply h.transfer hk h'
  rw [← mul_assoc,R.swap_put h',mul_assoc,R.put_swap h',mul_assoc]

theorem factor_base (R : Slots A B s) (hm : M 0 = 1) (i : Fin s) (c : ℂ) :
    coeff 0 (R.factor M i c) = 1 := by
  rw [factor,slotSeries,substitute_zero,Function.comp_apply,hm,map_one]

theorem factor_first (R : Slots A B s) (hs : 0 < s) (M : ℕ → Block A)
    (i : Fin s) (c : ℂ) :
    coeff 1 (R.factor M i c) = lead s • R.put i (M 1) :=
  substitute_one hs c _

theorem factor_second (R : Slots A B s) (hs : 0 < s) (M : ℕ → Block A)
    (i : Fin s) (c : ℂ) :
    secondLog (R.factor M i c) =
      lead s ^ 2 • R.put i (2*M 2 - M 1*M 1) +
      (lead s ^ 2 * (4*c)) • R.put i (M 1) := by
  rw [factor,slotSeries,substitute_log hs]
  simp only [put,Function.comp_apply,map_sub,two_mul,map_add,map_mul]

theorem Projects.ordered_pair (h : R.Projects E) (hk : Corner κ E) (hs : 0 < s)
    (M : ℕ → Block A) (i k : Fin s) :
    κ (coeff 1 (R.factor M i (label i)) * coeff 1 (R.factor M k (label k))) =
      κ (coeff 1 (R.factor M k (label k)) * coeff 1 (R.factor M i (label i))) := by
  simp only [factor_first _ hs,smul_mul_assoc,mul_smul_comm,map_smul]
  rw [h.pair hk i k]

end Slots
end Kpz.Yangian.Corrected.Symmetric
