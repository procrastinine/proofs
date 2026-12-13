module

public import Squeezing.WeightedVariational

@[expose] public section

/-!
# Root mean square control from pressure and a logarithmic mismatch
-/

noncomputable section
namespace Squeezing.WeightedTorque
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity Velocity.Pointer TowerIdentity
open Ward hiding ad
open scoped InnerProductSpace
variable {N : ℕ} {σ L R A B G T D : Op N} {x s t b z C K : ℝ}


variable {r q M : ℝ}

theorem mismatch_shift (d : Frame σ L) (G : Op N) (q : ℝ) (hb : q ≤ b) :
    rms σ (mismatch L G b) ≤ rms σ (mismatch L G q) + (b-q) := by
  have he : mismatch L G b = mismatch L G q + ((b-q:ℝ):ℂ) • (1:Op N) := by
    rw [mismatch,mismatch,Complex.ofReal_sub,sub_smul (b:ℂ) (q:ℂ) (1:Op N)]
    abel
  rw [he]
  apply (prepared_add d.positive).trans
  rw [prepared_smul d.positive,prepared_one d.trace,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hb),mul_one]

theorem mean_source (d : Frame σ L) (hG : G.toLinearMap.IsSymmetric)
    (hD : D.toLinearMap.IsSymmetric)
    (hc : Capped (G + (z:ℂ) • D) C) :
    z * mean σ D ≤ 1 + rms σ (mismatch L G C) := by
  have hi : (1:Op N).toLinearMap.IsSymmetric := fun _ _ => rfl
  have ht := test (G:=G+(z:ℂ) • D) d hi (hG.add (scalar_symmetric hD z)) hc C
  rw [one_mul,mul_one,one_pow,one_mul,mean_add,mean_scale,sub_self,Real.exp_zero] at ht
  have h₁ : ‖(1:Op N)‖ ≤ (1:ℝ) := by simp
  have hh := (abs_le.mp (prepared_mean (A:=mismatch L G C) d.positive d.trace)).2
  rw [mismatch,mean_sub] at hh
  unfold mismatch rms
  linarith only [ht,hh,pow_le_pow_left₀ (norm_nonneg _) h₁ 2]

def multiplier (K z : ℝ) :=
  1 + 4*(z*baseline K z^2 + 16*(baseline K z+K) + 24 + 8*K)/z

theorem multiplier_pos (hk : 0 ≤ K) (hz : 0 < z) : 0 < multiplier K z := by
  unfold multiplier baseline
  positivity

theorem quadratic (hk : 0 ≤ K) (hz : 0 < z) (hr : 1 ≤ r)
    (h : z*(x^2/4-baseline K z^2) ≤ 16*(baseline K z+K) + 8*x*(3*r) + 8*K*r) :
    x ≤ multiplier K z * r := by
  have hv := baseline_one hk hz
  rcases le_or_gt x 1 with hx|hx
  · have hm : 1 ≤ multiplier K z := by unfold multiplier baseline;exact le_add_of_nonneg_right (by positivity)
    exact hx.trans (one_le_mul_of_one_le_of_one_le hm hr)
  have hxr := one_le_mul_of_one_le_of_one_le hx.le hr
  apply le_of_mul_le_mul_left _ (show 0 < z*x by linarith only [mul_lt_mul_of_pos_left hx hz,hz])
  have he : z*x*(multiplier K z*r) = z*x*r +
      4*(z*baseline K z^2 + 16*(baseline K z+K) + 24 + 8*K)*(x*r) := by
    unfold multiplier
    field_simp
  rw [he]
  have hh := le_mul_of_one_le_right (show 0 ≤ z*baseline K z^2 + 16*(baseline K z+K)
    by have := zero_lt_one.trans_le hv;positivity) hxr
  have hr' := zero_lt_one.trans_le hr
  linarith only [h,hh,le_mul_of_one_le_left (mul_nonneg hk hr'.le) hx.le,
    mul_nonneg hz.le (zero_le_one.trans hxr)]


theorem moment (d : Frame σ L) (h : Controlled T G D K)
    (hp : Capped (G + (z:ℂ) • T) C) (hm : Capped (G + ((-z:ℝ):ℂ) • T) C)
    (hz : 0 < z) (hr : 1 ≤ r) (hd : mean σ D ≤ r)
    (he : rms σ (mismatch L G C) ≤ 2*r) :
    rms σ T ≤ multiplier K z * r := by
  have hK := h.nonneg
  apply quadratic hK hz hr
  refine (variational d h hp hm hz).trans (add_le_add (add_le_add ?_ ?_) ?_)
  · linarith only [hK]
  · exact mul_le_mul_of_nonneg_left (he.trans (by linarith only [hr]))
      (mul_nonneg (by norm_num) prepared_nonneg)
  exact mul_le_mul_of_nonneg_left hd (by positivity)

end Squeezing.WeightedTorque
