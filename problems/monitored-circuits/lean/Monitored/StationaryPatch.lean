module

public import Monitored.Correction

/-!
# Balancing arbitrary local Poisson generators on a product equilibrium
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Monitored.Clock

open Bonds

variable {I : Type*} [Fintype I] [DecidableEq I] (P : Bonds I)

/-- Use the product distribution on the updated bits as reference measure for
the jump rates. The intensity is included in the density. -/
structure Update (I : Type*) where
  region : Set I
  rate : Sample I → Sample I → ℝ
  nonneg (x y) : 0 ≤ rate x y
  first (y) : Local region (fun x => rate x y)
  second (x) : Local region (rate x)

namespace Update

variable (L : Update I)

def put (x y : Sample I) := keep (· ∈ L.region) y x

def act (f : Obs I) (x : Sample I) :=
  P.avg fun y => L.rate x y * (f x - f (L.put x y))

def flux (x : Sample I) := P.avg fun y => L.rate x y - L.rate y x

def energy (f : Obs I) := P.avg (fun x => P.avg (fun y =>
   L.rate x y * (f x - f (L.put x y)) ^ 2)) / 2

theorem flux_local : Local L.region (L.flux P) := by
  intro x y he
  unfold flux
  apply congrArg P.avg
  funext z
  exact congrArg₂ (· - ·) (L.first z _ _ he) (L.second z _ _ he)

omit [Fintype I] [DecidableEq I] in
theorem put_rate (x y : Sample I) :
    L.rate (L.put x y) (L.put y x) = L.rate y x :=
  (L.first _ _ _ fun _ hi => keep_of _ _ hi).trans (L.second _ _ _ fun _ hi => keep_of _ _ hi)

omit [Fintype I] [DecidableEq I] in
theorem put_invol (x y : Sample I) : L.put (L.put x y) (L.put y x) = x := by
  funext i
  by_cases hi : i ∈ L.region <;> simp [put,keep,hi]

theorem arrive (f : Obs I) :
    P.avg (fun x => P.avg (fun y => L.rate x y * f (L.put x y))) =
      P.avg (fun x => P.avg (fun y => L.rate y x * f x)) := by
  let S := fun _ : Sample I => fun i => i ∉ L.region
  have h := P.refresh_avg (S := S) (fun _ _ => rfl)
    (fun z => L.rate z.2 z.1 * f z.1)
  have h₁ (x y : Sample I) : keep (S x) x y = L.put x y := by
    funext i
    by_cases hi : i ∈ L.region <;> simp [put,keep,S,hi]
  have h₂ (x y : Sample I) : keep (S x) y x = L.put y x := by
    funext i
    by_cases hi : i ∈ L.region <;> simp [put,keep,S,hi]
  simp only [h₁,h₂,put_rate] at h
  exact h

theorem act_avg (f : Obs I) :
    P.avg (L.act P f) = P.avg (fun x => L.flux P x * f x) := by
  unfold act flux
  simp only [mul_sub,avg_sub,arrive,avg_mul_const,sub_mul]

@[simp] theorem act_one : L.act P (fun _ => 1) = fun _ => 0 := by
  ext
  simp [act]

theorem flux_avg : P.avg (L.flux P) = 0 := by
  simpa using (L.act_avg P (fun _ => 1)).symm

theorem act_linear (f g : Obs I) (a c : ℝ) :
    L.act P (fun x => a * f x + c * g x) = fun x => a * L.act P f x + c * L.act P g x := by
  ext
  simp only [act,← avg_const_mul,← avg_add]
  congr 1
  ext
  ring

theorem act_pull {u : Obs I} (hu : Local L.regionᶜ u) (f : Obs I) :
    L.act P (fun x => u x * f x) = fun x => u x * L.act P f x := by
  have h (x y) : u (L.put x y) = u x := hu _ _ fun _ hi => keep_of_not _ _ hi
  ext x
  simp only [act,h,← avg_const_mul]
  congr 1
  ext
  ring

theorem act_square (f : Obs I) :
    2 * P.avg (fun x => f x * L.act P f x) =
      2 * L.energy P f + P.avg (fun x => L.flux P x * f x ^ 2) := by
  rw [← L.act_avg P (fun x => f x ^ 2),energy,mul_div_cancel₀ _ (by norm_num)]
  simp only [act,← avg_const_mul,← avg_add]
  congr 1
  ext
  congr 1
  ext
  ring

end Update

end Monitored.Clock
