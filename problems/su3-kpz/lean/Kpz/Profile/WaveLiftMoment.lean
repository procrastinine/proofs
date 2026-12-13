import Kpz.Profile.WaveLiftEstimate
import Kpz.Profile.WaveLagRate
import Kpz.Profile.ScatterPairedGap

/-!
# The initial separation controls the angular estimate

Each paired channel relaxes independently at the reciprocal square of
the width plus the absolute rapidity. Interpolation with the initial
norm loses only one logarithm of the width. Thus a bound of order
logarithm squared on that norm suffices for the integrated phase.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}


open scoped Matrix.Norms.L2Operator

theorem paired_moments {K : ℝ} (hK : 0 ≤ K) (htq : trace q = 0)
    (hb : ∀ (i : RowIndex d) (u t : ℝ) (ht : t ∈ Ico (0:ℝ) 1),
      ‖cutDifference q i u 0 t (by simp) (by rw [abs_of_nonneg ht.1]; exact ht.2.le)‖ ≤
        K * log (2*((i.2:ℝ)+1))^2) :
    ∃ B c : ℝ, 0 ≤ B ∧ 0 < c ∧ c ≤ 1 ∧
      ∀ (i : RowIndex d) (u t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) (l : ℕ),
        let s := (i.2:ℝ)+1
        let z := cutDifference q i u 0 t (by simp) (by rw [abs_of_nonneg ht.1]; exact ht.2.le)
        ‖⟪z,averaged z l⟫_ℂ‖ ≤ B*(1+log s)^4 / (1 + c/((s+|u|)^2*(1+log s)))^l := by
  obtain ⟨A,c,hA,hc,hg⟩ := paired_gap d
  let B := K+2*A*‖q‖
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B^2*exp 1,min 1 c,by positivity,by positivity,min_le_left _ _,?_⟩
  intro i u t ht l s z
  let R := exteriorRectangle (row_height i) (i.2+1)
  have ht₀ : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2.le
  let G := fun (x : ℝ) (h : |x| ≤ 1) =>
    R.pairedAsGate (Nat.succ_pos _) (row_height_lt i) (Nat.succ_pos _) u x h
  have hs : 1 ≤ s := by simp [s]
  have hs' : 0 < s := zero_lt_one.trans_le hs
  have hl := log_nonneg hs
  have h₁ : log (2*s) ≤ 1+log s := by
    rw [log_mul (by norm_num) hs'.ne']
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h₂ : ‖z‖ ≤ B*(1+log s)^2 := (hb i u t ht).trans
    (mul_le_mul (le_add_of_nonneg_right (by positivity))
      (pow_le_pow_left₀ (log_nonneg (by linarith)) h₁ 2) (sq_nonneg _) hB)
  have hd (x : ℝ) (hx : |x| ≤ 1) (l : ℕ) :
      normalizedHS ((averageChannel (G x hx))^[l] (R.pairCharge q)) ≤
        A*s*‖q‖*exp (-(l:ℝ)*c/(s+|u|)^2) := by
    have h := hg _ _ _ R (Nat.succ_pos _) (row_height_lt i) (Nat.succ_pos _) u x hx q htq l
    rw [Nat.cast_succ] at h
    exact h
  have h₃ : 2*A*‖q‖ ≤ B*(1+log s)^2 :=
    (le_add_of_nonneg_left hK).trans
      (le_mul_of_one_le_right hB (one_le_pow₀ (le_add_of_nonneg_right hl)))
  have h₄ := moment_rate (G := G 0 (by simp)) (H := G t ht₀)
    (Q := R.pairCharge q) (P := R.pairCharge q) (m := 1) h₂ hs
    (show 0 < s+|u| by positivity) hc (fun l => by
      refine (add_le_add (hd 0 (by simp) l) (hd t ht₀ l)).trans ?_
      rw [pow_one]
      calc
        _ = (2*A*‖q‖)*s*exp (-(l:ℝ)*c/(s+|u|)^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ hs'.le) (exp_pos _).le)
    l
  refine h₄.trans ?_
  rw [Nat.cast_one,show (B*(1+log s)^2)^2*exp 1 = B^2*exp 1*(1+log s)^4 by ring]
  gcongr
  exact min_le_right _ _

end Kpz.Profile.Cut
