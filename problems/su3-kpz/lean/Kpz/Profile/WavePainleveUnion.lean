module

public import Kpz.Profile.WavePainleveTransport

/-!
# Joining the coupled polynomials along the scalar spline

The coupled table need only run over the integration interval. The
rightmost scalar jet is therefore supplied by the next unused scalar
piece, while the final values of the coupled variables are stored
explicitly.
-/

@[expose] public section

noncomputable section

open Set

namespace Kpz.Profile.Painleve

variable {c b Y : ℤ} {us : List Seed} {es : List Entry} {last : Six ℤ}

theorem solve_panels (ht : c+2*(us.length:ℤ) = 193) (hc : check c us = true)
    (hn : es ≠ []) (hp : panels b Y last c es.length us es = true) :
    ∃ p, Solution b (Y/(unitScale:ℝ)) (spline c us) p
      (knot c) (knot (c+2*(es.length:ℤ))) ∧
      p (knot c) = readRow (tangent b Y (joint us) (getLeft last es)) ∧
      p (knot (c+2*(es.length:ℤ))) =
        readRow (tangent b Y (joint (us.drop es.length)) last) := by
  induction es generalizing c us with
  | nil => contradiction
  | cons e es ih =>
    cases us with
    | nil => simp [panels] at hp
    | cons u us =>
      simp only [List.length_cons,panels,Bool.and_eq_true,here] at hp
      obtain ⟨p,hp₀,hp₁,hp₂⟩ := single_panel (c:=c) hp.1
      have hf : Solution b (Y/(unitScale:ℝ)) (spline c (u::us)) p (knot c) (knot (c+2)) :=
        hp₀.replace (fun _ h => (first_value h.2).symm)
      by_cases hz : es = []
      · subst es
        simp only [List.length_cons,List.length_nil,zero_add,Int.natCast_one,mul_one]
        exact ⟨p,hf,hp₁,hp₂⟩
      have hc' := hc
      simp only [check,Bool.and_eq_true] at hc'
      obtain ⟨z,hz₀,hz₁,hz₂⟩ := ih (next_grid ht) hc'.2 hz hp.2
      have hh : Solution b (Y/(unitScale:ℝ)) (spline c (u::us)) z (knot (c+2))
          (knot (c+2+2*(es.length:ℤ))) :=
        hz₀.replace (fun _ h => (remaining ht hc h.1).symm)
      have he := hp₂.trans hz₁.symm
      have hl := knot_step c
      have hr := knot_add (c+2) es.length
      simp only [List.length_cons,next_knot]
      exact ⟨_,hf.join hh hl hr he,(splice_left hl).trans hp₁,(splice_right he hr).trans hz₂⟩

end Kpz.Profile.Painleve
