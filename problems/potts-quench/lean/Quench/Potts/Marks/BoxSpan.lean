module

public import Quench.FK.Span
public import Quench.Potts.Marks.BoxMirror

/-!
# Reducing an arbitrary finite spin measurement to the positive cone

Average over the colour permutations. The resulting function is even
and depends only on colour differences from one site. Splitting its
finite Fourier series by sign now gives two neutral observables with
nonnegative character coefficients.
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

variable [Fintype C] [DecidableEq C]

def recolour (F : Box → ℝ) (z : Box) :=
  (∑ g : Equiv.Perm C, F (fun i p => g (z i p))) / Fintype.card (Equiv.Perm C)

theorem recolour_perm (F : Box → ℝ) (z : Box) (g : Equiv.Perm C) :
    recolour F (fun i p => g (z i p)) = recolour F z := by
  refine congrArg (· / (Fintype.card (Equiv.Perm C):ℝ)) ?_
  exact Equiv.sum_comp (Equiv.mulRight g) (fun h : Equiv.Perm C => F (fun i p => h (z i p)))

variable {l : ℝ} {P : Bulk l}

section
variable [Nonempty C] [NeZero n] [NeZero m] (D : Calibrated C P)
include D

theorem patchSum_recolour (F : Box → ℝ) :
    patchSum P n m (recolour F) = patchSum P n m F := by
  let f (g : Equiv.Perm C) (z : Box) := F (fun i p => g (z i p))
  have he (g : Equiv.Perm C) : patchSum P n m (f g) = patchSum P n m F := by
    let e := (Equiv.refl (Fin m)).arrowCongr (Twist.global (Fin n) g)
    have hw (x : ArrayAt C n m) :
        weight (scale P) (bond l) (e x) = weight (scale P) (bond l) x := by
      unfold weight pathWeight
      exact prod_congr rfl fun i _ => congrFun (congrFun (transfer_global D g)
        (x i)) (x (finRotate m i))
    refine Fintype.sum_equiv e _ _ fun x => ?_
    rw [hw]
    rfl
  have hh : patchSum P n m (recolour F) =
      (∑ g, patchSum P n m (f g)) / Fintype.card (Equiv.Perm C) := by
    simp only [patchSum,recolour,mul_div_assoc',Finset.mul_sum,← Finset.sum_div]
    rw [sum_comm]
  rw [hh]
  simp only [he,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

end

variable [AddCommGroup C] [NeZero j]

def differences (C : Type*) [AddCommGroup C] (j : ℕ) [NeZero j] :
    ArrayAt C j j →+ ArrayAt C j j where
  toFun z i p := z i p-z 0 0
  map_zero' := by ext; simp
  map_add' := by intro x y;ext;simp;abel

theorem split_mirror (D : Calibrated C P) (F : Box → ℝ) :
    ∃ Y Z : BoxMark C j,
      PositiveFourier Y.read ∧ PositiveFourier Z.read ∧
      (∀ c : C, Y.neutral (Equiv.addRight c)) ∧
      (∀ c : C, Z.neutral (Equiv.addRight c)) ∧
      ∀ (n m : ℕ) [NeZero n] [NeZero m],
        (mirror F).mean P n m = Y.mean P n m - Z.mean P n m := by
  obtain ⟨G,H,hG,hH,he⟩ := FK.positive_span (recolour F)
    (fun z => recolour_perm F z (Equiv.neg C))
  let U (G : Box → ℝ) (z : Box) := G (differences C j z)
  have hu (G : Box → ℝ) (c : C) : (mirror (U G)).neutral (Equiv.addRight c) := by
    apply mirror_neutral
    intro z
    exact congrArg G (by ext;simp [differences])
  refine ⟨mirror (U G),mirror (U H),mirror_positive (hG.pull _),mirror_positive (hH.pull _),
    hu G,hu H,fun n m _ _ => ?_⟩
  have h : recolour F = fun z => U G z - U H z := by
    funext z
    exact (recolour_perm F z (Equiv.subRight (z 0 0))).symm.trans
      (congrFun he (differences C j z))
  rw [mirror_mean D,mirror_mean D,mirror_mean D,← patchSum_recolour D F,h,← sub_div]
  simp only [patchSum,mul_sub,sum_sub_distrib]

end Quench.Potts.SpinTorus.BoxMark
