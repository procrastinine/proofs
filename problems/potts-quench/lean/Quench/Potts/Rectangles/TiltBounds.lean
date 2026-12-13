module

public import Quench.Potts.Rectangles.ObliqueLine

/-!
# Uniform tilted traces at every integer height of a comparable rectangle
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n m : ℕ} {l : ℝ}
  {P : Bulk l} (D : Calibrated C P) (Ω : Vacuum (finRotate n) C) {z : ℂ}

variable {a b t u : ℝ}

open Spatial

variable {i j : ℕ}

variable (L : RowLine C (finRotate n)) (S : RowSpectrum C n) {w A : ℝ}

variable {ι : Type*} {f : Filter ι} {N M K : ι → ℕ} {ε : ℝ}

open TraceBound

namespace TorusBound
variable (H : TorusBound C P)
include D H

theorem tilt_bound (hw : |w| ≤ H.height) (ha : 0 < a) (b : ℝ) :
    ∃ U : ℝ, 0 < U ∧ ∀ n k : ℕ, 0 < n → Even n → 4 ≤ k →
      a*n ≤ (k:ℝ) → (k:ℝ) ≤ b*n → rectangleTrace C P n k (obliquePoint w) ≤ U := by
  let g := penalty C * exp (π*|w|)
  have hg : 0 ≤ g := mul_nonneg (penalty_nonneg C) (exp_pos _).le
  let B := exp (H.growth*b + H.growth/(a/4)) * H.bound
  have hb : 0 < B := mul_pos (exp_pos _) H.bound_pos
  refine ⟨exp (g*b) * B,by positivity,?_⟩
  intro n k hn hen hk h₁ h₂
  have hs := shorter_ratio hk
  have hs' := shorter_le k
  have h₃ : a/4*n ≤ (shorter k:ℝ) := by
    have h : (k:ℝ) ≤ 4*shorter k := by exact_mod_cast hs
    linarith
  have h₄ : (shorter k:ℝ) ≤ b*n := le_trans
    (by exact_mod_cast (by omega : shorter k ≤ k)) h₂
  have h₅ : rectangleTrace C P n (shorter k) (obliquePoint w) ≤ B :=
    H.compact (by positivity) b hn (by omega) hen (shorter_even k) h₃ h₄ (oblique_re w)
      (by simpa using hw)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₅ (exp_pos _).le)
  obtain ⟨S⟩ := row_spectrum C n
  rw [S.sum_eq D _ (oblique_re w),S.sum_eq D _ (oblique_re w),mul_sum]
  refine sum_le_sum fun i _ => ?_
  have ht : ‖(S.line i).bare P (obliquePoint w)‖^2 ≤ exp (g/n) := by
    simpa only [oblique_im] using D.bare_bound (S.line i) hn (oblique_band w)
  refine (power_rel hg (sq_nonneg _) ht (by omega : shorter k ≤ k)).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (by positivity))
  rw [div_le_iff₀ (by positivity),mul_assoc g b]
  exact mul_le_mul_of_nonneg_left h₂ hg

end TorusBound

end Quench.Potts
end
