module

public import Squeezing.GraphSpinAngleShell

@[expose] public section

/-!
# Even and odd spin increments have different first differences
-/

noncomputable section
namespace Squeezing.GraphSpin.Angle
variable {S q a b : ℝ} {d i j k l N : ℕ}


theorem flat (S q : ℝ) :
    |shape 0 S (q+1)-shape 0 S q| ≤ 12*(1+|q|) := by
  have := abs_nonneg q
  rw [shape,shape]
  exact abs_le.mpr ⟨by linarith [neg_le_abs q],by linarith [le_abs_self q]⟩

theorem two_steps (hs : 4 ≤ S) (hq : |q| ≤ S/4) :
    |shape 2 S (q+1)-shape 2 S q| ≤ 12*(1+|q|) := by
  have h₀ : |q| ≤ S/2 := by linarith
  have h₁ := next_bound hs hq
  have ha := shell_change hs hq le_rfl (by linarith)
  have hb := shell_change hs hq (a:=S+1) (by linarith) le_rfl
  obtain ⟨hx,hx'⟩ := shell_bounds hs h₀ le_rfl (by linarith)
  obtain ⟨hy,hy'⟩ := shell_bounds hs h₁ (a:=S+1) (by linarith) le_rfl
  rw [show shape 2 S (q+1)-shape 2 S q =
    (shell S (q+1)-shell S q)*shell (S+1) (q+1) +
      (shell (S+1) (q+1)-shell (S+1) q)*shell S q by simp only [shape]; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (by linarith : 0 ≤ shell (S+1) (q+1)),
    abs_of_nonneg (by linarith : 0 ≤ shell S q)]
  linarith only [ha,hb,abs_nonneg q,mul_le_mul_of_nonneg_left hy' (abs_nonneg (shell S (q+1)-shell S q)),
    mul_le_mul_of_nonneg_left hx' (abs_nonneg (shell (S+1) (q+1)-shell (S+1) q))]

theorem one_step (hs : 4 ≤ S) (hq : |q| ≤ S/4) :
    |shape 1 S (q+1)-shape 1 S q| ≤ 4*S := by
  have ha := shell_change hs hq le_rfl (by linarith)
  obtain ⟨hx,hx'⟩ := shell_bounds hs (next_bound hs hq) le_rfl (by linarith)
  rw [show shape 1 S (q+1)-shape 1 S q = shell S (q+1)+(shell S (q+1)-shell S q)*q by
    simp only [shape]; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ shell S (q+1))]
  linarith only [hs,hq,hx',ha,mul_le_mul_of_nonneg_left (by linarith : |q| ≤ S)
    (abs_nonneg (shell S (q+1)-shell S q))]

theorem even_center (hd : d=0 ∨ d=2) (hs : 4 ≤ S) (hq : |q| ≤ 1) :
    S^2/4 ≤ |shape d S q| := by
  rcases hd with rfl|rfl
  · have he := pow_le_pow_left₀ (abs_nonneg _) hq 2
    rw [sq_abs] at he
    rw [shape]
    exact le_trans (by nlinarith) (neg_le_abs _)
  have ha := (shell_bounds hs (q:=q) (by linarith) le_rfl (by linarith)).1
  change S^2/4 ≤ |shell S q * shell (S+1) q|
  have hb := (shell_bounds hs (q:=q) (a:=S+1) (by linarith) (by linarith) le_rfl).1
  exact (show S^2/4=S/2*(S/2) by ring).le.trans
    ((mul_le_mul ha hb (by linarith) (by linarith)).trans (le_abs_self _))

theorem top_intensity (hs : 4 ≤ S) :
    S^2 ≤ step (S+1) S * shape 1 S S := by
  rw [step,shape,shell,show (S+1)*(S+1+1)-S*(S+1) = 2*S+2 by ring,
    show (S+1)^2-S^2 = 2*S+1 by ring,mul_left_comm]
  have hh := Real.sqrt_le_sqrt (by linarith : 2*S+1 ≤ 2*S+2)
  have ht := mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg (2*S+1))
  rw [Real.mul_self_sqrt (by linarith : 0 ≤ 2*S+1)] at ht
  exact (show S^2=S*S by ring).le.trans
    (mul_le_mul_of_nonneg_left (by linarith) (by linarith))

end Squeezing.GraphSpin.Angle
