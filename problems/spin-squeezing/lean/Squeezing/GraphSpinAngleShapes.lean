module

public import Squeezing.GraphSpin

@[expose] public section

/-!
# Charge dependence of a rank-two spin tensor

Consecutive charge blocks of a traceless quadratic observable satisfy a
three-term recurrence. These scalar identities also hold at the two ends
of a spin ladder, where one matrix element vanishes.
-/

noncomputable section
namespace Squeezing.GraphSpin.Angle
variable {S q a b : ℝ} {d i j k l N : ℕ}


def step (S q : ℝ) := Real.sqrt (S*(S+1)-q*(q+1))

def pair (d : ℕ) (S q : ℝ) := step S q * step (S+d) q

def center (d : ℕ) (S q : ℝ) :=
  S*(S+1)+(S+d)*(S+d+1)-2*q^2-6

def shell (S q : ℝ) := Real.sqrt ((S+1)^2-q^2)

/-- The charge dependence for increments zero, one and two of the spin length. -/
def shape (d : ℕ) (S q : ℝ) := match d with
  | 0 => 3*q^2-S*(S+1)
  | 1 => q*shell S q
  | _ => shell S q * shell (S+1) q

theorem step_pos (hq : -S-1 < q) (hs : q < S) : 0 < step S q := by
  apply Real.sqrt_pos_of_pos
  linarith only [mul_pos (sub_pos.mpr hs) (show 0 < S+q+1 by linarith)]

theorem step_sq (hq : -S-1 ≤ q) (hs : q ≤ S) : step S q ^ 2 = (S-q)*(S+q+1) := by
  rw [step,show S*(S+1)-q*(q+1) = (S-q)*(S+q+1) by ring]
  exact Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hs) (by linarith))

theorem shell_pos (hq : |q| ≤ S) : 0 < shell S q := by
  apply Real.sqrt_pos_of_pos
  exact sub_pos.mpr (by
    have he := pow_lt_pow_left₀ (show |q| < S+1 by linarith) (abs_nonneg q) (by norm_num : 2 ≠ 0)
    rwa [sq_abs] at he)

theorem shell_sq (hq : |q| ≤ S+1) : shell S q ^ 2 = (S+1-q)*(S+1+q) := by
  rw [shell,show (S+1)^2-q^2=(S+1-q)*(S+1+q) by ring]
  obtain ⟨ha,hb⟩ := abs_le.mp hq
  exact Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))


theorem cross_one (hq : |q| ≤ S) :
    pair 1 S q * shell S (q+1) = (S-q)*(S+2+q)*shell S q := by
  obtain ⟨hl,hu⟩ := abs_le.mp hq
  have hh : 0 ≤ (S-q)*(S+2+q) := mul_nonneg (by linarith) (by linarith)
  apply (sq_eq_sq₀ (by unfold pair step shell; positivity)
    (mul_nonneg hh (by unfold shell; positivity))).mp
  simp only [pair,Nat.cast_one,mul_pow]
  rw [step_sq (by linarith) hu,step_sq (by linarith) (by linarith),
    shell_sq (q:=q+1) (S:=S) (abs_le.mpr ⟨by linarith,by linarith⟩),
    shell_sq (q:=q) (S:=S) (abs_le.mpr ⟨by linarith,by linarith⟩)]
  ring

theorem cross_two (hq : |q| ≤ S) :
    pair 2 S q * (shell S (q+1) * shell (S+1) (q+1)) =
      (S-q)*(S+3+q)*(shell S q * shell (S+1) q) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hq
  have hh : 0 ≤ (S-q)*(S+3+q) := mul_nonneg (by linarith) (by linarith)
  apply (sq_eq_sq₀ (by unfold pair step shell; positivity)
    (mul_nonneg hh (by unfold shell; positivity))).mp
  simp only [pair,Nat.cast_ofNat,mul_pow]
  rw [step_sq (by linarith) hu,step_sq (by linarith) (by linarith),
    shell_sq (q:=q+1) (S:=S) (abs_le.mpr ⟨by linarith,by linarith⟩),
    shell_sq (q:=q+1) (S:=S+1) (abs_le.mpr ⟨by linarith,by linarith⟩),
    shell_sq (q:=q) (S:=S) (abs_le.mpr ⟨by linarith,by linarith⟩),
    shell_sq (q:=q) (S:=S+1) (abs_le.mpr ⟨by linarith,by linarith⟩)]
  ring


theorem pair_flip (d : ℕ) (S q : ℝ) :
    pair d S (q-1) = pair d S (-q) := by
  have hh (a : ℝ) : step a (q-1) = step a (-q) := by
    rw [step,step]
    congr 1
    ring
  rw [pair,pair,hh,hh]

theorem shell_neg (S q : ℝ) : shell S (-q) = shell S q := by
  rw [shell,shell,neg_sq]

theorem recurrence (hd : d ≤ 2) (hq : |q| ≤ S) :
    center d S q * shape d S q =
      pair d S q * shape d S (q+1)+pair d S (q-1) * shape d S (q-1) := by
  have hq' : |-q| ≤ S := by rwa [abs_neg]
  rw [pair_flip,show q-1=-(-q+1) by ring]
  interval_cases d
  · obtain ⟨ha,hb⟩ := abs_le.mp hq
    simp only [shape,pair,Nat.cast_zero,add_zero,←sq,center]
    rw [step_sq (q:=q) (S:=S) (by linarith) hb,step_sq (q:=-q) (S:=S) (by linarith) (by linarith)]
    ring
  · simp only [shape,shell_neg,center,Nat.cast_one]
    rw [mul_left_comm _ (q+1) (shell S (q+1)),cross_one hq,
      mul_left_comm _ (-(-q+1)) (shell S (-q+1)),cross_one hq',shell_neg]
    ring
  · simp only [shape,shell_neg,center,Nat.cast_ofNat]
    rw [cross_two hq,cross_two hq',shell_neg,shell_neg]
    ring

end Squeezing.GraphSpin.Angle
