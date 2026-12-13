import Kpz.Profile.JetPoles

/-!
# The neighbours at each height

At a fictitious height zero or d the contribution of the vertical
edge vanishes. The same happens at width zero. This lets the four
directions be paired before the integral in rapidity is evaluated.
-/
noncomputable section

open Real Filter Set MeasureTheory

namespace Kpz.Profile.Cut.Jet
open Scatter.Cell

variable {d : ℕ}

namespace Cauchy

variable (a : Plane d) (n : ℕ) (j : Fin 2) (u : ℝ)

lemma neighbour_sum (f : ℝ → ℝ) (h₀ : f 0 = 0) (hd : f d = 0) :
    (∑ b : Plane d, if b.val+1 = a.val ∨ a.val+1 = b.val then f (height b) else 0) =
      f ((height a:ℝ)-1) + f ((height a:ℝ)+1) := by
  have hsplit (b : Plane d) :
      (if b.val+1 = a.val ∨ a.val+1 = b.val then f (height b) else 0) =
      (if b.val+1 = a.val then f (height b) else 0) +
      (if a.val+1 = b.val then f (height b) else 0) := by
    by_cases h : b.val+1 = a.val
    · simp [h, show a.val+1 ≠ b.val by omega]
    · simp [h]
  simp_rw [hsplit,Finset.sum_add_distrib]
  congr 1
  · by_cases h : a.val = 0
    · simp [height, h, h₀]
    · let b : Plane d := ⟨a.val-1,by omega⟩
      have hb : b.val+1 = a.val := by dsimp [b]; omega
      rw [Finset.sum_eq_single b]
      · rw [ite_eq_left hb]
        congr 1
        simp [height,hb]
      · intro c _ hc
        exact ite_eq_right (by have hh : c.val ≠ b.val := fun e => hc (Fin.ext e); omega)
      · simp
  · by_cases h : a.val+1 < d-1
    · let b : Plane d := ⟨a.val+1,h⟩
      rw [Finset.sum_eq_single b]
      · rw [ite_eq_left (rfl : a.val+1 = b.val)]
        simp [b,height]
      · intro c _ hc
        exact ite_eq_right (fun e => hc (Fin.ext e.symm))
      · simp
    · have hh (b : Plane d) : a.val+1 ≠ b.val := by omega
      have he : (height a:ℝ)+1=d := by exact_mod_cast (show height a+1=d by unfold height; omega)
      simp [hh,he,hd]

lemma vertical_sum :
    ∑ b : Plane d, vertical b a n * adjoint j b n u =
      ((height a:ℝ)-1)*(d-((height a:ℝ)-1))/d *
        edge j ((n:ℝ)+1+((height a:ℝ)-1)) u +
      ((height a:ℝ)+1)*(d-((height a:ℝ)+1))/d *
        edge j ((n:ℝ)+1+((height a:ℝ)+1)) u := by
  let f := fun (r : ℝ) => r*(d-r)/d * edge j ((n:ℝ)+1+r) u
  rw [← neighbour_sum a f (by simp [f]) (by simp [f])]
  apply Finset.sum_congr rfl
  intro b _
  unfold vertical
  split
  · exact vertical_eq j u b n
  · simp

lemma prior :
    previous (fun m => lateral a m * adjoint j a m u) n =
      (n:ℝ)*(n+d:ℝ)/d * edge j (n+height a:ℝ) u := by
  cases n with
  | zero => simp [previous]
  | succ n =>
    rw [previous, lateral_eq]
    push_cast
    rfl

lemma inward_sum : inward j a n u =
    ((n:ℝ)+1+d-height a) / d *
      ((((n:ℝ)+1+height a)-2) * edge j ((n:ℝ)+1+height a-1) u +
       (((n:ℝ)+1+height a)+2) * edge j ((n:ℝ)+1+height a+1) u) := by
  rw [inward,lateral_eq,prior,vertical_sum]
  push_cast
  ring_nf

end Cauchy
end Kpz.Profile.Cut.Jet
