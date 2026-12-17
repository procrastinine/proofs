import Kpz.YangianCorrected.PreserveSlots

/-!
# Centred doublet shifts and their action on a family of tensor slots
-/

noncomputable section
namespace Kpz.Yangian.Corrected.Symmetric

open PowerSeries Fundamental Kpz.Lax

variable {s : ℕ} {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
variable {q j : Triple A} {M : ℕ → Block A}


def label (i : Fin s) : ℂ := (i.val:ℂ)+(1-(s:ℂ))/2

theorem label_succ {i j : Fin s} (h : i.val+1 = j.val) : label j = label i + 1 := by
  unfold label
  rw [← h,Nat.cast_add_one]
  ring

theorem label_rev (i : Fin s) : label (Fin.revPerm i) = -star (label i) := by
  have ht : i.rev.val+1+i.val = s := by rw [Fin.val_rev];omega
  have ht' : (i.rev.val:ℂ)+1+(i.val:ℂ) = (s:ℂ) := by exact_mod_cast ht
  change label i.rev = _
  simp only [label,Complex.star_def,map_add,map_div₀,map_natCast,map_sub,map_one,map_ofNat]
  linear_combination ht'

theorem bounded_labels (i : Fin s) : ‖label i‖ ≤ (s:ℝ)/2 := by
  have he : label i = ((↑i.val+(1-(s:ℝ))/2:ℝ):ℂ) := by simp [label]
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_le]
  have hi : (i.val:ℝ)+1 ≤ s := by exact_mod_cast i.isLt
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i.val]

structure Slots (A B : Type*) [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] (s : ℕ) where
  physical : A →ₐ[ℂ] B
  U : Fin s → MU B (Fin 2)
  commute : ∀ i x, (U i).Comm (physical x)
  separate : ∀ i j, i ≠ j → (U i).Commutes (U j)

namespace Slots

variable (R : Slots A B s)

def swap (i j : Fin s) := Kpz.Lax.swap (R.U i) (R.U j)

def factor (M : ℕ → Block A) (i : Fin s) (c : ℂ) :=
  slotSeries R.physical (R.U i) (R.commute i) s c M

def whole (M : ℕ → Block A) := product (R.factor M) label

def SymmetricEnds (E : B) :=
  ∀ i j, i ≠ j → E * R.swap i j = E ∧ R.swap i j * E = E

theorem exchange (hm : Solution q j M) (hs : 0 < s) {E : B} (he : R.SymmetricEnds E) :
    Exchange (fun i j => C (R.swap i j)) (R.factor M) (C E) where
  left i j h := by rw [← map_mul,(he i j h).1]
  right i j h := by rw [← map_mul,(he i j h).2]
  involution i j h := by rw [← map_mul,swap,swap_mul_swap (R.separate i j h),map_one]
  flip i j h c := swap_series (R.commute i) (R.commute j) (R.separate i j h) _ _ _
  apart i j t h h' c := swap_series_comm (R.commute i) (R.commute j) (R.commute t)
    (R.separate t i h) (R.separate t j h') _ _ _
  move i j h c d := hm.equal_slots (R.separate i j h) hs c d

end Slots
end Kpz.Yangian.Corrected.Symmetric
