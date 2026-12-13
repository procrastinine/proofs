module

public import Squeezing.GraphSpinAngleShapes

@[expose] public section

/-!
# The change of a ladder coefficient in the central half
-/

noncomputable section
namespace Squeezing.GraphSpin.Angle
variable {S q a b : ℝ} {d i j k l N : ℕ}


theorem shell_bounds (hs : 4 ≤ S) (hq : |q| ≤ S/2) (ha : S ≤ a) (hb : a ≤ S+1) :
    S/2 ≤ shell a q ∧ shell a q ≤ 2*S := by
  have hd := shell_sq (show |q| ≤ a+1 by linarith)
  have hz : 0 ≤ S/2 := by linarith
  have he := pow_le_pow_left₀ (abs_nonneg _) hq 2
  rw [sq_abs] at he
  constructor
  · exact le_of_sq_le_sq (by nlinarith [sq_nonneg (a-S)]) (by unfold shell; positivity)
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg q]) (by linarith)

theorem next_bound (hs : 4 ≤ S) (hq : |q| ≤ S/4) : |q+1| ≤ S/2 :=
  (abs_add_le q 1).trans (by rw [abs_one]; linarith)

theorem shell_change (hs : 4 ≤ S) (hq : |q| ≤ S/4) (ha : S ≤ a) (hb : a ≤ S+1) :
    |shell a (q+1)-shell a q| * S ≤ 2*|q|+1 := by
  have h₀ : |q| ≤ S/2 := by linarith
  have h₁ := next_bound hs hq
  have ht := (shell_bounds hs h₀ ha hb).1
  have hu := (shell_bounds hs h₁ ha hb).1
  have h : S ≤ shell a (q+1)+shell a q := by linarith
  refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans ?_
  rw [←abs_of_nonneg (show 0 ≤ shell a (q+1)+shell a q by linarith)]
  rw [←abs_mul,show (shell a (q+1)-shell a q)*(shell a (q+1)+shell a q) = shell a (q+1)^2 - shell a q^2 by ring,shell_sq (by linarith : |q+1| ≤ a+1),
    shell_sq (by linarith : |q| ≤ a+1)]
  exact abs_le.mpr ⟨by linarith only [le_abs_self q],by linarith only [neg_le_abs q]⟩

end Squeezing.GraphSpin.Angle
