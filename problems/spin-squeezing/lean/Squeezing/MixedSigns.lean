module

public import Squeezing.MixedStrobe

@[expose] public section

/-!
# Independent rotations through either sign of an angle

A uniform sign at every site produces a dephasing factor $\cos\theta$.
The choice is made separately at each site, so a pair of matrix indices
differing at $k$ sites acquires the $k$th power of this factor.
-/

noncomputable section
namespace Squeezing.Mixed

open ChainOperators Exchange ThermalQuench
open scoped InnerProductSpace

variable {N : ℕ}

def binaryRotation (θ : ℝ) (b : Config N) := rotation θ (fun j => sgn (b j))

def uniformMean (A : Config N → Op N) : Op N := ∑ b, (law 0 b:ℂ) • A b

theorem law_fair (b : Config N) : law 0 b = 1/(2:ℝ)^N := by
  simp [law,bias]

theorem uniform_element (A : Config N → Op N) (x y : Config N) :
    element (uniformMean A) x y = ∑ b, (law 0 b:ℂ) * element (A b) x y := by
  simp only [element,uniformMean,sum_apply,inner_sum,smul_apply,inner_smul_right]

theorem uniform_dephase (A : Config N → Op N) (p : ℝ) :
    uniformMean (fun b => dephase p (A b)) = dephase p (uniformMean A) := by
  apply element_ext
  intro x y
  rw [uniform_element,dephase_element,uniform_element,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [dephase_element]
  ring

theorem uniform_evolve (A : Config N → Op N) (V : Op N) :
    uniformMean (fun b => evolve V (A b)) = evolve V (uniformMean A) :=
  (evolve_sum V _ A).symm

theorem binary_commutes (θ : ℝ) (b : Config N) :
    Commute (binaryRotation θ b) (jz N) := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro x
  change (phase θ _ x)*((∑ i,z x i)*v x) = (∑ i,z x i)*((phase θ _ x)*v x)
  ring

def binaryFactor (θ : ℝ) (i j s : Bool) :=
  Complex.exp (((θ*(sgn i-sgn j)/2:ℝ):ℂ)*(sgn s:ℂ)*Complex.I)

theorem binary_site (θ : ℝ) (i j : Bool) :
    ∑ s, (bias 0 s:ℂ)*binaryFactor θ i j s = multiplier (Real.cos θ) i j := by
  have he : Complex.exp ((θ:ℂ)*Complex.I) + Complex.exp (-((θ:ℂ)*Complex.I)) =
      2*Complex.cos (θ:ℂ) := by
    rw [Complex.cos,neg_mul]
    ring
  cases i <;> cases j <;> norm_num [bias,binaryFactor,sgn,multiplier]
  · ring_nf
    linear_combination he/2
  · ring_nf
    linear_combination he/2

theorem uniform_binary (θ : ℝ) (A : Op N) :
    uniformMean (fun b => evolve (binaryRotation θ b) A) = dephase (Real.cos θ) A := by
  apply element_ext
  intro x y
  have he (b : Config N) :
      (law 0 b:ℂ)*element (evolve (binaryRotation θ b) A) x y =
        (∏ j, (bias 0 (b j):ℂ)*binaryFactor θ (x j) (y j) (b j))*element A x y := by
    rw [binaryRotation,rotation,evolve_diagonal]
    change (law 0 b:ℂ) * (pairPhase θ x y (fun j => sgn (b j)) * element A x y) = _
    rw [pairPhase_product,law,Complex.ofReal_prod,Finset.prod_mul_distrib,←mul_assoc]
    rfl
  rw [uniform_element,dephase_element]
  simp_rw [he]
  rw [←Finset.sum_mul]
  simp_rw [←binary_site]
  rw [Fintype.prod_sum]

end Squeezing.Mixed
