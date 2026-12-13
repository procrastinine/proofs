module

public import Squeezing.WeightedControl
public import Squeezing.GraphEnergyMeanMeasurement

@[expose] public section

/-!
# A weighted variational bound at one scale
-/

noncomputable section
namespace Squeezing.WeightedTorque
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity Velocity.Pointer TowerIdentity
open Ward hiding ad
open scoped InnerProductSpace
variable {N : ℕ} {σ L R A B G T D : Op N} {x s t b z C K : ℝ}


def mismatch (L G : Op N) (b : ℝ) := L + (b:ℂ) • (1:Op N) - G

theorem tilted_test (d : Frame σ L) (ha : A.toLinearMap.IsSymmetric)
    (hg : G.toLinearMap.IsSymmetric) (ht : T.toLinearMap.IsSymmetric)
    (hc : Capped (G + (z:ℂ) • T) C) (hn : ‖A‖ ≤ 2) (b : ℝ) :
    mean σ (A*G*A) + z * mean σ (A*T*A) -
      mean σ (A^2*(L+(b:ℂ) • (1:Op N))) ≤ 4*Real.exp (C-b) := by
  have hx := test (G:=G + (z:ℂ) • T) d ha (hg.add (scalar_symmetric ht z)) hc b
  rw [mul_add,add_mul,scalar_right,scalar_left,mean_add,mean_scale] at hx
  refine hx.trans ?_
  rw [mul_comm 4]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) hn 2).trans (by norm_num))
    (Real.exp_pos _).le

theorem paired_test (d : Frame σ L) (h : Controlled T G D K)
    (a : Spectrum T) (hs : 0 < s) (hb : 4*K ≤ s)
    (hp : Capped (G + (z:ℂ) • T) C) (hm : Capped (G + ((-z:ℝ):ℂ) • T) C) (b : ℝ) :
    z * (mean σ (a.plus s*T*a.plus s)-mean σ (a.minus s*T*a.minus s)) ≤
      8*Real.exp (C-b) + 2*mean σ (a.H s*mismatch L G b) + 4*K*mean σ D/s^2 := by
  have h₁ := tilted_test d (a.plus_symm s) h.energy h.torque hp (a.norm_pair hs).1 b
  have h₂ := tilted_test d (a.minus_symm s) h.energy h.torque hm (a.norm_pair hs).2 b
  let X := L+(b:ℂ) • (1:Op N)
  have he : mean σ (a.plus s^2*X) + mean σ (a.minus s^2*X) =
      2*mean σ (a.H s*X) := by
    rw [←mean_add,←add_mul,a.circle hs,add_mul,mean_add,two_mul]
  unfold X at he
  rw [mismatch,mul_sub (a.H s),mean_sub]
  linarith only [h₁,h₂,he,h.disturbance a d hs hb]

theorem scaled_test (d : Frame σ L) (h : Controlled T G D K)
    (a : Spectrum T) (hs : 0 < s) (hb : 4*K ≤ s)
    (hp : Capped (G + (z:ℂ) • T) C) (hm : Capped (G + ((-z:ℝ):ℂ) • T) C) (b : ℝ) :
    z * mean σ (a.eval (response s)) ≤
      8*Real.exp (C-b)*s + mean σ (a.eval (mass s)*mismatch L G b) +
        4*K*mean σ D*(1/s) := by
  rw [a.response_eval,a.mass_eval,mean_scale,mean_sub,scalar_left,mean_scale,add_mul,mean_add]
  have he : 4*K*mean σ D*(1/s) = s*(4*K*mean σ D/s^2) := by field_simp
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left (paired_test d h a hs hb hp hm b) hs.le]

end Squeezing.WeightedTorque
