module

public import Squeezing.GraphEnergyClippedGain

@[expose] public section

/-!
# A bound on the full change in spectral mass

A second multiplier controls all nonconstant intensities at the cost
of the ordinary inverse trace. Pairing that estimate with any centered
energy bound gives a geometric mean of the two trace costs.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset
open scoped ComplexConjugate

variable {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
open scoped Classical
variable {A : Mode Γ → ℝ} {E g μ : ℝ}
namespace Walk
variable (p : Walk Γ)
variable {c b : ℝ}


theorem plain_weight (hp : p.connected) (ha : Valid A) (k : Mode Γ) :
    p.rate k * (p.witness A 0 k)^2 * (4*A k+2) ≤ 4*p.inverse 0 k := by
  by_cases hk : k = 0
  · simp [hk,p.rate_zero,inverse]
  have hr := hp k hk
  simp only [inverse,ite_eq_right hk,add_zero,witness,offset,zero_mul,sub_zero,one_mul]
  split
  · rename_i h
    field_simp
    linarith only [p.average_le ha,h]
  simp
  positivity

theorem plain_square (hp : p.connected) (z : p.Estimate A E) :
    (p.gainSum A 0)^2 ≤ 36*E*p.trace 0 := by
  have ht := p.common_dual z (p.witness A 0)
  simp only [p.witness_eq hp] at ht
  have he := sum_le_sum (s:=univ) fun k _ => p.plain_weight hp z.toValid k
  rw [←Finset.mul_sum] at he
  refine ht.trans ((mul_le_mul_of_nonneg_left he
    (mul_nonneg (by norm_num) z.energy)).trans_eq ?_)
  unfold trace
  ring

theorem plain_discrepancy (ha : Valid A) (hb : (volume Γ-1)*b = volume Γ/4-A 0)
    (hh : b ≤ p.average A) :
    ∑ k ∈ univ.erase (0 : Mode Γ), |A k-b| ≤ 2*p.gainSum A 0 := by
  have he (k : Mode Γ) : |A k-b| = 2*max (b-A k) 0 - (b-A k) := by
    rw [abs_identity,neg_sub]
    ring
  simp only [he,sum_sub_distrib,←Finset.mul_sum,sum_level ha hb b,sub_self,mul_zero,sub_zero]
  rw [gainSum,←sum_erase_add _ _ (mem_univ (0:Mode Γ)),
    show p.gain A 0 0 = 0 by simp [gain,p.offset_zero],add_zero]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine sum_le_sum fun k hk => ?_
  rw [gain,offset,ite_eq_right (mem_erase.mp hk).1,zero_mul,sub_zero,one_mul]
  exact max_le_max (sub_le_sub hh le_rfl) le_rfl

theorem centered_conserved (hp : p.connected) (z : p.Estimate A E) (hc : c ≤ 1)
    (hb : (volume Γ-1)*b = volume Γ/4-A 0) (hg : 0 < g) (hs : g ≤ 1/144)
    (he : E = g * (volume Γ * (p.average A-b))) :
    E ≤ 288*g^2*p.inverseCost c ∧
      ∑ k ∈ univ.erase (0 : Mode Γ), |A k-b| ≤
        204*g*Real.sqrt (p.inverseCost c*p.trace 0) := by
  have hu := (p.gain_conserved hp z hc hb hg hs he).1
  have hh : b ≤ p.average A := by
    by_contra! h
    exact (not_lt_of_ge z.energy) (he.trans_lt (mul_neg_of_pos_of_neg hg
      (mul_neg_of_pos_of_neg (vol_pos Γ) (sub_neg.mpr h))))
  refine ⟨hu,(p.plain_discrepancy z.toValid hb hh).trans ?_⟩
  have hr := p.inverseCost_nonneg c
  have ht := p.trace_nonneg le_rfl
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg hr ht)]
  linarith only [p.plain_square hp z,mul_le_mul_of_nonneg_right hu ht,
    mul_nonneg (sq_nonneg g) (mul_nonneg hr ht)]

end Walk


end Squeezing.GraphEnergy.Clipped
