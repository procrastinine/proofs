module

public import Quench.Potts.Marks.BoxReflection
public import Quench.Potts.Marks.BoxPositive

/-!
# Reflection averaging of a local observable

Folding a measurement over both coordinate reflections preserves its
first moment and cannot increase its second. A positive Fourier
expansion and colour symmetry are preserved as well.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.SpinTorus.BoxMark

open FK (PositiveFourier)
open Heat
variable {C : Type*} {j n m : ℕ}
local notation "Box" => ArrayAt C j j

def mirror (F : Box → ℝ) : BoxMark C j where
  read z := (1/4) * (F z + F (flipTime z) + F (flipSpace z) + F (flipSpace (flipTime z)))
  revTime z := by
    change (1/4:ℝ) * (F (flipTime z) + F (flipTime (flipTime z)) +
      F (flipSpace (flipTime z)) + F (flipSpace (flipTime (flipTime z)))) = _
    rw [flipTime_twice]
    ring
  revSpace z := by
    change (1/4:ℝ) * (F (flipSpace z) + F (flipTime (flipSpace z)) +
      F (flipSpace (flipSpace z)) + F (flipSpace (flipTime (flipSpace z)))) = _
    rw [show flipTime (flipSpace z) = flipSpace (flipTime z) by rfl,flipSpace_twice,
      flipSpace_twice]
    ring

theorem mirror_neutral {F : Box → ℝ} {g : Equiv.Perm C}
    (h : ∀ z, F (fun i p => g (z i p)) = F z) :
    (mirror F).neutral g := by
  intro z
  exact congrArg (fun x : ℝ => 1/4*x) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h z) (h (flipTime z))) (h (flipSpace z)))
    (h (flipSpace (flipTime z))))

theorem mirror_positive [AddCommGroup C] {F : Box → ℝ} (h : PositiveFourier F) :
    PositiveFourier (mirror F).read := by
  let a : Box →+ Box := ⟨⟨flipTime,rfl⟩,fun _ _ => rfl⟩
  let b : Box →+ Box := ⟨⟨flipSpace,rfl⟩,fun _ _ => rfl⟩
  exact (((h.add (h.pull a)).add (h.pull b)).add (h.pull (b.comp a))).scale _ (by norm_num)

theorem mirror_sq (F : Box → ℝ) (z : Box) :
    (mirror F).read z ^ 2 ≤ (mirror (fun x => F x ^ 2)).read z := by
  have h (a b c d : ℝ) :
      (1/4*(a+b+c+d))^2 ≤ 1/4*(a^2+b^2+c^2+d^2) := by
    nlinarith [sq_nonneg (a-b),sq_nonneg (c-d),sq_nonneg (a+b-(c+d))]
  exact h _ _ _ _

variable [Fintype C] [DecidableEq C] [Nonempty C] [NeZero n] [NeZero m]
  {l : ℝ} {P : Bulk l} (D : Calibrated C P)

local notation "w₀" => weight (scale P) (bond l)
local notation "Z" => unmarked C (scale P) (bond l)

include D

theorem mirror_first (F : Box → ℝ) :
    (mirror F).first P n m = patchSum P n m F := by
  have he : (mirror F).first P n m = (1/4:ℝ) * (patchSum P n m F +
      patchSum P n m (fun z => F (flipTime z)) + patchSum P n m (fun z => F (flipSpace z)) +
      patchSum P n m (fun z => F (flipSpace (flipTime z)))) := by
    simp only [first,atSite_zero,mirror,patchSum,← sum_add_distrib,Finset.mul_sum]
    exact sum_congr rfl fun x _ => by ring
  rw [he,patchSum_time D,patchSum_time D (fun z => F (flipSpace z)),patchSum_space D]
  ring

theorem mirror_mean (F : Box → ℝ) :
    (mirror F).mean P n m = patchSum P n m F / Z n m := by rw [mean,mirror_first D]

theorem mirror_pair (F : Box → ℝ) :
    (mirror F).pair P (0:Fin m) (0:Fin n) ≤ patchSum P n m (fun z => F z ^ 2) := by
  rw [← pair_square _ P 0 0,← mirror_first D]
  simp only [first,atSite_zero]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (mirror_sq F _)
    (weight_nonneg _ (bond_dual D) (bond_pos D.ang D.acute) _)

end Quench.Potts.SpinTorus.BoxMark
