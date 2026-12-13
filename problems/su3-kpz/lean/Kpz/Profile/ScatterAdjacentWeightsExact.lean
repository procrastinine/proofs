import Kpz.Profile.ScatterAdjacentTrace

/-!
# Exact trace weights at all rectangular fusion endpoints

Horizontal and vertical products have different quadratic increments.
Testing the normalized trace decomposition on one off-diagonal pair
determines the coefficient of the vertical product.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.Rows.Gate Kpz.CurrentBound

namespace Kpz.Profile.Scatter

def verticalWeight (d a s : ℕ) : ℝ :=
  a * ((d:ℝ) - a) / (((s:ℝ)+a) * (s + (d:ℝ) - a))

variable {d a s : ℕ}

lemma verticalWeight_gt (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s) :
    0 < verticalWeight d a s := by
  have hd : (a:ℝ) < d := by exact_mod_cast ha
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha₀
  have ht : (a:ℝ) < s + (d:ℝ) := by linarith [(Nat.cast_nonneg (α := ℝ) s)]
  unfold verticalWeight
  positivity

lemma verticalWeight_lt (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s) :
    verticalWeight d a s < 1 := by
  have hd : (a:ℝ) < d := by exact_mod_cast ha
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have ht : (a:ℝ) < s + (d:ℝ) := by linarith
  rw [verticalWeight, div_lt_iff₀ (by positivity)]
  nlinarith [mul_nonneg hs'.le (Nat.cast_nonneg (α := ℝ) d)]

namespace RectangleModule

set_option maxHeartbeats 600000 in
lemma weight_from_trace (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s) {p : ℂ}
    (h : 2 * (traceFactor d a s:ℂ) =
      (1-p) * ((traceFactor d a (s+1):ℂ) + traceFactor d a (s-1)) +
      p * ((traceFactor d (a+1) s:ℂ) + traceFactor d (a-1) s)) :
    p = (verticalWeight d a s:ℂ) := by
  have hd₀ : (d:ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hd₂ : (d:ℂ)^2 - 1 ≠ 0 := by
    refine sub_ne_zero.mpr ?_
    have : 2 ≤ d := by omega
    exact_mod_cast (show d^2 ≠ 1 by nlinarith)
  have h₁ : (s:ℂ)+a ≠ 0 := by exact_mod_cast (show s+a ≠ 0 by omega)
  have h₂ : (s:ℂ)+d-a ≠ 0 := by
    refine sub_ne_zero.mpr ?_
    exact_mod_cast (show s+d ≠ a by omega)
  rw [verticalWeight]
  push_cast
  apply (eq_div_iff (mul_ne_zero h₁ h₂)).mpr
  unfold traceFactor at h
  push_cast [Nat.cast_sub hs, Nat.cast_sub ha₀] at h
  field_simp at h
  linear_combination h / 2

variable {ι κ μ ν σ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype μ] [DecidableEq μ] [Nonempty μ]
  [Fintype ν] [DecidableEq ν] [Nonempty ν] [Fintype σ] [DecidableEq σ] [Nonempty σ]
  [NeZero d]

set_option maxHeartbeats 600000 in
theorem adjacent_trace (R : RectangleModule ι d a s)
    (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)
    (A : RectangleModule κ d a (s+1)) (B : RectangleModule μ d a (s-1))
    (C : RectangleModule ν d (a+1) s) (D : RectangleModule σ d (a-1) s)
    {H : Matrix (κ × μ) (κ × μ) ℂ} {V : Matrix (ν × σ) (ν × σ) ℂ}
    {T : Matrix (ι × ι) (ι × ι) ℂ}
    (hh : (A.tensorPencil B).Consistent R.adjacentPencil H T)
    (hv : (C.tensorPencil D).Consistent R.adjacentPencil V T) :
    tauA T = (1 - (verticalWeight d a s:ℂ)) * tauA H + (verticalWeight d a s:ℂ) * tauA V := by
  obtain ⟨p,hp⟩ := (R.adjacent_splits ha₀ ha hs A B C D).normalized
  have hd : 2 ≤ d := by omega
  have hij : (⟨0,by omega⟩:Fin d) ≠ ⟨1,by omega⟩ := by simp
  have he := hp _ _ _ ((A.tensorPencil B).consistent_square R.adjacentPencil ⟨0,by omega⟩ ⟨1,by omega⟩)
    ((C.tensorPencil D).consistent_square R.adjacentPencil ⟨0,by omega⟩ ⟨1,by omega⟩)
  rw [R.adjacent_variance ha₀ ha hij, A.tensor_variance B hd ha.le ha.le hij,
    C.tensor_variance D hd (by omega) (by omega) hij] at he
  rw [← weight_from_trace ha₀ ha hs he]
  exact hp _ _ _ hh hv

end RectangleModule

end Kpz.Profile.Scatter
