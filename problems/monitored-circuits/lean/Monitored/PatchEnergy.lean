module

public import Monitored.PartitionLaw

/-!
# The generator insertion tested against an arbitrary exterior
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Monitored.Clock

open Bonds

variable {I : Type*} [Fintype I] [DecidableEq I] (P : Bonds I)

namespace Update

variable (L : Update I)

/-- A weighted squared change, allowing different tests in every exterior. -/
def localEnergy (h f : Obs I) :=
  P.avg (fun x => h x * P.avg (fun y => L.rate x y * (f x - f (L.put x y)) ^ 2)) / 2

theorem localEnergy_difference (f : Obs I) {h : Obs I} (hh : Local L.regionᶜ h) :
    L.energy P (fun x => (1 + h x) * f x) - L.energy P (fun x => (1 - h x) * f x) =
      4 * L.localEnergy P h f := by
  have he (x y) : h (L.put x y) = h x := hh _ _ (fun _ hi => keep_of_not _ _ hi)
  unfold energy localEnergy
  rw [← sub_div,← mul_div_assoc,← avg_const_mul,← avg_sub]
  apply congrArg (· / 2)
  apply congrArg P.avg
  funext x
  simp only [he,← avg_sub,← avg_const_mul]
  apply congrArg P.avg
  funext y
  ring

theorem balanced_weight (f : Obs I) {h : Obs I} (hh : Local L.regionᶜ h) :
    P.avg (fun x => h x * (f x * L.balanced P f x)) = L.localEnergy P h f := by
  have hp : Local L.regionᶜ (fun x => 1 + h x) :=
    fun x y he => congrArg (1 + ·) (hh x y he)
  have hm : Local L.regionᶜ (fun x => 1 - h x) :=
    fun x y he => congrArg (1 - ·) (hh x y he)
  have hd := L.localEnergy_difference P f hh
  rw [← L.balanced_square,← L.balanced_square, L.balanced_pull P hp, L.balanced_pull P hm,
    ← avg_sub] at hd
  apply mul_left_cancel₀ (show (4:ℝ) ≠ 0 by norm_num)
  rw [← hd,← avg_const_mul]
  apply congrArg P.avg
  funext x
  ring

/-- The outer partition can differ between the two arms of the history.
Both observations must use the same binary map of the patch. -/
theorem projection_weight (q : Sample I → Bool) (g : Sample I → Bool → Bool → ℝ)
    (hg : ∀ i j, Local L.regionᶜ (fun x => g x i j)) :
    P.avg (fun x => L.balanced P (fun y => g x (q x) (q y)) x) =
      L.localEnergy P (fun x => mixed (g x)) (value q) := by
  let a := fun x => g x false true - g x false false
  have ha : Local L.regionᶜ a :=
    fun x y he => congrArg₂ (· - ·) (hg _ _ x y he) (hg _ _ x y he)
  have hb : Local L.regionᶜ (fun x => mixed (g x)) := by
    intro x y he
    have hz (i j) : g x i j = g y i j := hg i j x y he
    simp only [mixed,hz]
  have he (x : Sample I) : (fun y => g x (q x) (q y)) = fun y =>
      (mixed (g x) * value q x + a x) * value q y + g x (q x) false := by
    funext y
    cases hx : q x <;> cases hy : q y <;> simp [value,hx,hy,mixed,a]
  have hf (x) : L.balanced P (fun y => g x (q x) (q y)) x =
      mixed (g x) * (value q x * L.balanced P (value q) x) +
      a x * L.balanced P (value q) x := by
    rw [he,balanced_affine]
    ring
  simp only [hf,avg_add,L.balanced_external P ha,L.balanced_weight P (value q) hb,add_zero]

end Update

end Monitored.Clock
