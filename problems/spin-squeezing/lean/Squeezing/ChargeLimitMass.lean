module

public import Squeezing.ChargeLimitGenerating
public import Squeezing.ChargeLimitRamp

@[expose] public section

/-!
# Binomial charge tails by exponential tilting
-/

noncomputable section
namespace Squeezing.ChargeLimit
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity hiding prepared
open Velocity.Pointer TowerIdentity
open Ward hiding ad
open scoped InnerProductSpace
open GibbsSymmetry Exchange FieldRotation HybridProduct SignedReadout ThermalTail SpinBath OAT
open Filter
open scoped Topology
variable {N : ℕ} {σ L R A B G T U F H : Op N} {p x h s t b z C u v q : ℝ}


def weighted (N : ℕ) (s m : ℝ) := Real.exp (s*(2*m/Real.sqrt N))

theorem shift (N : ℕ) (hu : 0 ≤ u) (m : ℝ) :
    weighted N (u+6) m ≤
    Real.exp ((u+6)*(u+6+5)) * ramp N u m ^ 2 +
      Real.exp (u+6-5) * weighted N (u+6-1) m +
      Real.exp (-(u+6)-5) * weighted N (u+6+1) m := by
  let z := 2*m/Real.sqrt N
  unfold weighted
  by_cases h₁ : z ≤ u+6-5
  · refine le_trans ?_ ((le_add_of_nonneg_left (by positivity)).trans
      (le_add_of_nonneg_right (by positivity)))
    rw [←Real.exp_add,Real.exp_le_exp]
    unfold z at h₁
    linarith only [h₁]
  by_cases h₂ : u+6+5 ≤ z
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [←Real.exp_add,Real.exp_le_exp]
    unfold z at h₂
    linarith only [h₂]
  refine le_trans ?_ ((le_add_of_nonneg_right (by positivity)).trans
    (le_add_of_nonneg_right (by positivity)))
  have hh : ramp N u m = 1 := by
    apply min_eq_left
    unfold z at h₁
    exact le_trans (by linarith only [h₁]) (le_max_right _ _)
  rw [hh,one_pow,mul_one,Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left (le_of_not_ge h₂) (by positivity)

theorem tails (hn : 0 < (N:ℝ)) (s : ℝ) :
    Real.exp (s-5) * avg N (weighted N (s-1)) +
      Real.exp (-s-5) * avg N (weighted N (s+1)) ≤
      Real.exp (s^2/2-1/2)/2 := by
  refine (add_le_add (mul_le_mul_of_nonneg_left (mgf_upper hn (s-1)) (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_left (mgf_upper hn (s+1)) (Real.exp_pos _).le)).trans ?_
  rw [←Real.exp_add,←Real.exp_add,show s-5+(s-1)^2/2 = s^2/2-1/2-4 by ring,
    show -s-5+(s+1)^2/2 = s^2/2-1/2-4 by ring,Real.exp_sub _ 4]
  field_simp
  linarith only [Real.add_one_le_exp 4]

def price (u : ℝ) := (u+6)^2/2+5*(u+6)+1/2

theorem lower (hn : 0 < (N:ℝ)) (hu : 0 ≤ u) (hs : (u+6)^4 ≤ N) :
    Real.exp (-price u)/2 ≤ mass N u := by
  let s := u+6
  have ha : Real.exp (s^2/2-1/2) ≤ avg N (weighted N s) := by
    refine le_trans ?_ (mgf_lower hn (show 0 ≤ s by unfold s; positivity))
    rw [Real.exp_le_exp]
    have hh : s^4/(2*N) ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [show s^4 ≤ N from hs]
    linarith only [hh]
  have hw := avg_le N (shift N hu)
  rw [avg_add,avg_add,avg_mul,avg_mul,avg_mul] at hw
  have he : Real.exp (s^2/2-1/2)/2 ≤ Real.exp (s*(s+5))*mass N u := by
    have ht := tails hn s
    unfold mass
    unfold s at ha ht ⊢
    linarith only [ha,ht,hw]
  rw [show -price u = (s^2/2-1/2) - s*(s+5) by unfold price s; ring,
    Real.exp_sub,div_right_comm,div_le_iff₀ (Real.exp_pos _),mul_comm (mass N u)]
  exact he

end Squeezing.ChargeLimit
