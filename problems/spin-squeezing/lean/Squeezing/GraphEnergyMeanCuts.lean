module

public import Squeezing.GraphEnergyMeanOrbit
public import Squeezing.GraphDynamicsCut

@[expose] public section

/-!
# A decomposition of total spin by spectral cuts

The jumps in the Casimir eigenvalues are the weights of the successive
total-spin projectors. Averaging a signed measurement with these weights
produces a square, up to two scalar corrections of fixed sign.
-/

noncomputable section
namespace Squeezing.GraphEnergy.MeanField
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open GraphDynamics GraphSpin GibbsSymmetry
variable {N l r : ℕ} {m : ℝ}

def jump (N l : ℕ) := value N l - value N (l+1)

theorem jump_eq (N l : ℕ) : jump N l = (N:ℝ)-2*l := by
  simp only [jump,value,spin,Nat.cast_add,Nat.cast_one]
  ring

theorem jump_bounds (h : l < N/2) : 0 ≤ jump N l ∧ jump N l ≤ N := by
  rw [jump_eq]
  exact ⟨sub_nonneg.mpr (by exact_mod_cast (show 2*l ≤ N by omega)),
    sub_le_self _ (by positivity)⟩

theorem jump_sum (N r : ℕ) : ∑ i ∈ Finset.range r, jump N i = value N 0-value N r := by
  induction r with
  | zero => simp
  | succ r ih => rw [Finset.sum_range_succ,ih,jump]; ring

theorem jump_tail (N : ℕ) (hl : l ≤ r) :
    ∑ i ∈ Finset.range r, (if l ≤ i then jump N i else 0) = value N l - value N r := by
  induction r,hl using Nat.le_induction with
  | base =>
    rw [sub_self]
    exact Finset.sum_eq_zero fun i hi => ite_eq_right (not_le.mpr (Finset.mem_range.mp hi))
  | succ r hr ih => rw [Finset.sum_range_succ,ih,ite_eq_left hr,jump]; ring

theorem jump_cut (N : ℕ) :
    ∑ i ∈ Finset.range (N/2), (jump N i:ℂ) • cut N i =
      casimir N - (value N (N/2):ℂ) • (1:Op N) := by
  apply ContinuousLinearMap.ext
  intro v
  apply P_ext
  intro l
  by_cases hl : l ≤ N/2
  · have hs (i) :
        P N l (((jump N i:ℂ) • cut N i) v) =
          ((if l ≤ i then jump N i else 0:ℝ):ℂ) • P N l v := by
      rw [smul_apply,map_smul,cut_P]
      split <;> simp
    rw [sum_apply,map_sum,sub_apply,smul_apply,one_apply_eq_self,map_sub,map_smul,
      ←mul_apply_eq_comp,P_casimir,smul_apply,←sub_smul,←Complex.ofReal_sub,
      ←jump_tail N hl,Complex.ofReal_sum,Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => hs i
  rw [P_zero (by omega),zero_apply,zero_apply]

theorem jump_mass (N : ℕ) (hn : 0 < N) (hm : m < 1/2) (hm' : 0 ≤ m) :
    (∑ i ∈ Finset.range (N/2), jump N i) + (value N 0+value N (N/2)) +
      (2*(N:ℝ)^2*m^2) ≤ 2*(N:ℝ)^2 := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  rw [jump_sum]
  have ha := (sq_le_sq₀ hm' (by norm_num : (0:ℝ)≤1/2)).mpr hm.le
  simp only [value,spin,Nat.cast_zero]
  nlinarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg (N:ℝ)),
    mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg (α:=ℝ) N)]

def spinError (N : ℕ) (m : ℝ) : Op N :=
  casimir N - (((N:ℝ)^2*m^2:ℝ):ℂ) • (1:Op N)

def reverseWeight (N : ℕ) (m : ℝ) := 2*(N:ℝ)^2*m^2

def forwardWeight (N : ℕ) := value N 0+value N (N/2)

theorem value_pos (hl : 2*l ≤ N) : 0 ≤ value N l := by
  have h := spin_nonneg hl
  unfold value
  positivity

theorem reverseWeight_nonneg (N : ℕ) (m : ℝ) : 0 ≤ reverseWeight N m := by
  unfold reverseWeight
  positivity

theorem forwardWeight_nonneg (N : ℕ) : 0 ≤ forwardWeight N :=
  add_nonneg (value_pos (by omega)) (value_pos (by omega))

def signedCut (A : Op N) (i : ℕ) := cut N i * A + cut N i * A - A

theorem signed_sum (N : ℕ) (A : Op N) :
    (∑ i ∈ Finset.range (N/2), (jump N i:ℂ) • signedCut A i) =
      (casimir N * A + casimir N * A) -
      ((value N 0+value N (N/2):ℝ):ℂ) • A := by
  simp only [signedCut,smul_sub,smul_add,←scalar_mul,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,←Finset.sum_mul,jump_cut,←Finset.sum_smul,
    ←Complex.ofReal_sum,jump_sum]
  rw [sub_mul,scalar_mul,one_mul]
  push_cast
  module

theorem signed_square (N : ℕ) (m : ℝ) :
    (∑ i ∈ Finset.range (N/2), (jump N i:ℂ) • signedCut (spinError N m) i) +
      (forwardWeight N:ℂ) • spinError N m - (reverseWeight N m:ℂ) • spinError N m =
      ((2:ℝ):ℂ) • (spinError N m)^2 := by
  rw [signed_sum,sq,spinError,sub_mul,scalar_mul,one_mul,reverseWeight,forwardWeight]
  push_cast
  module

theorem mean_range (ρ : Op N) (r : ℕ) (f : ℕ → Op N) :
    mean ρ (∑ i ∈ Finset.range r, f i) = ∑ i ∈ Finset.range r, mean ρ (f i) := by
  induction r with
  | zero => rw [Finset.range_zero,Finset.sum_empty,Finset.sum_empty,mean_zero]
  | succ r ih => rw [Finset.sum_range_succ,mean_add,ih,Finset.sum_range_succ]

theorem signed_mean (ρ : Op N) (m : ℝ) :
    (∑ i ∈ Finset.range (N/2), jump N i * mean ρ (signedCut (spinError N m) i)) +
      forwardWeight N * mean ρ (spinError N m) - reverseWeight N m * mean ρ (spinError N m) =
      2*mean ρ ((spinError N m)^2) := by
  have hh := congrArg (mean ρ) (signed_square N m)
  simpa only [mean_sub,mean_add,mean_range,mean_scale] using hh

end Squeezing.GraphEnergy.MeanField
