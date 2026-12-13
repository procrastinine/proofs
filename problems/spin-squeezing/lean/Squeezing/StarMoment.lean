module

public import Squeezing.BinomialMoment
public import Squeezing.PairCrossover

@[expose] public section

/-!
# Exact charge moments through order ten
-/

noncomputable section
namespace Squeezing.Star
open Filter
open scoped Topology

open Exchange SpinBath Finset

variable {N : ℕ}

/-- The scalar multiplying the polarized charge component Z^(2j). -/
def moment (N j : ℕ) : ℝ := (∑ x : Config N, bathCharge x^(2*j))/(2:ℝ)^N

def normalized (N j : ℕ) : ℝ := moment N j / (N:ℝ)^j

theorem identity (N j : ℕ) (g : ℝ → ℝ)
    (h : ∀ t, g t+g (t-2) = t^(2*j+1)-(t-2)^(2*j+1)) :
    moment N (j+1) = (N:ℝ)*((∑ x : Config N, g (bathCharge x))/(2:ℝ)^N) := by
  let f := fun x : ℝ => 2*(2*x)^(2*j+1)
  let v := fun x : ℝ => g (2*x)
  have hv (x y : ℝ) (hxy : x-y=1) : (f x - f y)/2 = v x + v y := by
    unfold f v
    rw [show 2*y=2*x-2 by linarith,h]
    ring
  have hh := BinomialMoment.transfer N f v fun x y hxy => (hv x y hxy).le
  have hl := BinomialMoment.transfer N (fun x => -f x) (fun x => -v x) fun x y hxy =>
    by linarith only [hv x y hxy]
  simp only [mul_neg,sum_neg_distrib,neg_le_neg_iff] at hl
  have he := hh.antisymm hl
  have hf (x : ℝ) : x/2 * f (x/2) = x^(2*(j+1)) := by
    unfold f
    rw [show 2*(x/2)=x by ring,show 2*(j+1) = 2*j+1+1 by omega,pow_succ]
    ring
  have hg (x : ℝ) : v (x/2) = g x := by unfold v; rw [show 2*(x/2)=x by ring]
  simp only [hf,hg] at he
  rw [moment,he,mul_div_assoc]

theorem zero (N : ℕ) : moment N 0 = 1 := by simp [moment,Config]

theorem recursion_1 (N : ℕ) :
    moment N 1 = (N:ℝ)*(1*moment N 0) := by
  have h := identity N 0 (fun t => 1*t^(2*0)) (by intro t; norm_num )
  simp only [←mul_sum] at h
  unfold moment at *
  rw [show 0+1 = 1 by rfl] at h
  rw [h]
  ring

theorem recursion_2 (N : ℕ) :
    moment N 2 = (N:ℝ)*(3*moment N 1 - 2*moment N 0) := by
  have h := identity N 1 (fun t => 3*t^(2*1) - 2*t^(2*0)) (by intro t; norm_num ; ring)
  simp only [←mul_sum,sum_sub_distrib] at h
  unfold moment at *
  rw [show 1+1 = 2 by rfl] at h
  rw [h]
  ring

theorem recursion_3 (N : ℕ) :
    moment N 3 = (N:ℝ)*(5*moment N 2 - 20*moment N 1 + 16*moment N 0) := by
  have h := identity N 2 (fun t => 5*t^(2*2) - 20*t^(2*1) + 16*t^(2*0)) (by intro t; norm_num ; ring)
  simp only [←mul_sum,sum_sub_distrib,sum_add_distrib] at h
  unfold moment at *
  rw [show 2+1 = 3 by rfl] at h
  rw [h]
  ring

theorem recursion_4 (N : ℕ) :
    moment N 4 = (N:ℝ)*(7*moment N 3 - 70*moment N 2 + 336*moment N 1 - 272*moment N 0) := by
  have h := identity N 3 (fun t => 7*t^(2*3) - 70*t^(2*2) + 336*t^(2*1) - 272*t^(2*0)) (by intro t; norm_num ; ring)
  simp only [←mul_sum,sum_sub_distrib,sum_add_distrib] at h
  unfold moment at *
  rw [show 3+1 = 4 by rfl] at h
  rw [h]
  ring

theorem recursion_5 (N : ℕ) :
    moment N 5 = (N:ℝ)*(9*moment N 4 - 168*moment N 3 + 2016*moment N 2 - 9792*moment N 1 + 7936*moment N 0) := by
  have h := identity N 4 (fun t => 9*t^(2*4) - 168*t^(2*3) + 2016*t^(2*2) - 9792*t^(2*1) + 7936*t^(2*0)) (by intro t; norm_num ; ring)
  simp only [←mul_sum,sum_sub_distrib,sum_add_distrib] at h
  unfold moment at *
  rw [show 4+1 = 5 by rfl] at h
  rw [h]
  ring

end Squeezing.Star
