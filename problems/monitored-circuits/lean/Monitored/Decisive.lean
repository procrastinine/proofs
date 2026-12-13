module

public import Monitored.Joint

/-!
# Forcing a decisive exchange with one sign for every exterior
-/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped Kronecker

namespace Monitored.Exclusion

abbrev Pair := Bool × Bool

def YesNo {A : Type*} (f : A → ℝ) := ∀ x, f x = 0 ∨ f x = 1

variable {U X : Type*} (f : Pair × (U × X) → ℝ)

def delta (u : U) (x : X) := f ((true,false),u,x) - f ((false,true),u,x)

def Useful (u : U) := (∀ y, 0 ≤ delta f u y) ∨ (∀ y, delta f u y ≤ 0)

/-- Among the four local states there can be a change, possibly
upon modifying other bits within the patch. The change can then be
witnessed by a swap whose direction is independent of the exterior. -/
def LocalTest :=
  ∀ (x : X) (u : U) (a b : Pair), f (a,u,x) ≠ f (b,u,x) →
    ∃ v, Useful f v ∧ delta f v x ≠ 0

def good (u : U) (x : X) : ℝ := by
  classical exact if Useful f u then |delta f u x| else 0

theorem good_nonneg (u : U) (x : X) : 0 ≤ good f u x := by
  unfold good
  split <;> simp

theorem good_le [Fintype X] {K : Table X} (hk : Joint K) (u : U) :
    score K (good f u) ≤ score K (delta f u) := by
  classical
  by_cases hu : Useful f u
  · refine le_of_eq (sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_)
    simp only [good,ite_eq_left hu]
    rcases hu with h|h
    · simp [abs_of_nonneg (h _)]
    · simp [abs_of_nonpos (h _)]
  · simpa [good, hu, score,bil] using score_nonneg hk.psd (delta f u)

theorem YesNo.gap {A : Type*} {g : A → ℝ} (h : YesNo g) {x y : A}
    (he : g x ≠ g y) : |g x - g y| = 1 := by
  rcases h x with h₁|h₁ <;> rcases h y with h₂|h₂ <;> simp_all

variable {f}

theorem LocalTest.controls [Fintype U] (h : LocalTest f) (hf : YesNo f)
    (u : U) (a b : Pair) (x : X) :
    |f (a,u,x) - f (b,u,x)| ≤ ∑ v, good f v x := by
  by_cases he : f (a,u,x) = f (b,u,x)
  · rw [he,sub_self,abs_zero]
    exact sum_nonneg fun v _ => good_nonneg _ _ _
  obtain ⟨v,hv,he'⟩ := h x u a b he
  apply le_trans _ (single_le_sum (fun w _ => good_nonneg f w x) (mem_univ v))
  have h₁ := hf.gap (sub_ne_zero.mp he')
  simp only [hf.gap he, good, ite_eq_left hv,delta,h₁,le_refl]

variable [Fintype U] [Fintype X]

def change (f : Pair × (U × X) → ℝ) (a b : Pair) : U × X → ℝ :=
  fun z => f (a,z) - f (b,z)

theorem LocalTest.estimate [DecidableEq U] (h : LocalTest f) (hf : YesNo f)
    {Q : Table U} {K : Table X} {d : ℝ} (hq : Joint Q) (hk : Joint K) (hδ : Floor Q d)
    (hd : 0 ≤ d) (a b : Pair) :
    d * score (Q ⊗ₖ K) (change f a b) ≤
    (Fintype.card U : ℝ) * score (Q ⊗ₖ K) (change f (true,false) (false,true)) := by
  let V := ∑ i, score K (delta f i)
  have hd' : d * V ≤ score (Q ⊗ₖ K) (change f (true,false) (false,true)) :=
    score_floor hδ hk.psd (change f (true,false) (false,true))
  have hV : score (Q ⊗ₖ K) (change f a b) ≤ (Fintype.card U : ℝ) * V := by
    refine score_tensor_le hq hk.psd (change f a b) (fun i => ?_)
    refine (hk.score_le (f := fun x => f (a,i,x) - f (b,i,x))
      (g := fun x => ∑ v, good f v x) (h.controls hf i a b)).trans ?_
    exact (bil_sum hk.psd (good f)).trans
      (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => good_le f hk i) (by positivity))
  exact (mul_le_mul_of_nonneg_left hV hd).trans
    ((mul_left_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left hd' (by positivity)))

end Monitored.Exclusion
