import Kpz.Profile.JetSlope

/-!
# The adjoint transition in Cauchy coordinates

A difference of two normalized Cauchy densities gives the Green
function. The two branches of the transition cancel different
factors of its numerator. Summing the neighbours that move the
sum of width and height in the same direction leaves only that sum
in the Cauchy arguments.
-/
noncomputable section

open Real Filter Set MeasureTheory

namespace Kpz.Profile.Cut.Jet
open Scatter.Cell

variable {d : ℕ}

namespace Cauchy

def gap (j : Fin 2) (x u : ℝ) :=
  component j (x-1) u / (x-1) - component j (x+1) u / (x+1)

def edge (j : Fin 2) (x u : ℝ) := gap j x u / x

variable {s x : ℝ} (j : Fin 2) (u : ℝ)

lemma denominator_step (x u : ℝ) :
    denominator (x+1) u - denominator (x-1) u = x := by
  unfold denominator
  ring

lemma gap_eq (hx : 1 < x) : gap j x u =
    rational j (x / (2 * π)) u (denominator (x-1) u) (denominator (x+1) u) := by
  have hm : 0 < x-1 := by linarith
  have hp : 0 < x+1 := by linarith
  have ha := denominator_pos hm u
  have hb := denominator_pos hp u
  have he := denominator_step x u
  by_cases hj : j = 0
  · simp only [gap, component, law, rational, hj, ite_true]
    field_simp
    linarith
  · simp only [gap, component, slopeLaw, law, rational, ite_eq_right hj]
    field_simp
    linear_combination u * (denominator (x+1) u + denominator (x-1) u) * he

variable (a : Plane d) (n : ℕ)

lemma leading (a : Plane d) (n : ℕ) : 2 ≤ ((n:ℝ)+1+(height a)) := by
  have hh : 1 ≤ (height a:ℝ) := by exact_mod_cast height_pos a
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma adjoint_eq :
    adjoint j a n u = ((n:ℝ)+1+d-height a) / d * gap j ((n:ℝ)+1+height a) u := by
  rw [gap_eq j u (by linarith [leading a n])]
  unfold adjoint green rational
  ring

lemma lateral_eq :
    lateral a n * adjoint j a n u =
    ((n:ℝ)+1) * ((n:ℝ)+1+d) / d * edge j ((n:ℝ)+1+height a) u := by
  have hx : 0 < (n:ℝ)+1+height a := by positivity
  have hs : 0 < (n:ℝ)+1+d-height a := by
    have hh : (height a:ℝ) < d := by exact_mod_cast height_lt a
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [adjoint_eq]
  unfold lateral branch edge
  field_simp
  ring

lemma vertical_eq :
    branch d (height a) ((n:ℝ)+1) * adjoint j a n u =
    height a * ((d:ℝ)-height a) / d * edge j ((n:ℝ)+1+height a) u := by
  have hx : 0 < (n:ℝ)+1+height a := by positivity
  have hs : 0 < (n:ℝ)+1+d-height a := by
    have hh : (height a:ℝ) < d := by exact_mod_cast height_lt a
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [adjoint_eq]
  unfold branch edge
  field_simp

end Cauchy
end Kpz.Profile.Cut.Jet
