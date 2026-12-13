module

public import Squeezing.GraphSpinAngleRowsModel

@[expose] public section

/-!
# Scaling of the angular estimate for nonuniform signed kernels
-/

noncomputable section
namespace Squeezing.GraphSpin.Angle
open ChainOperators GraphDynamics GraphCost GuardHilbert OAT CubicTime Filter
  Conjecture MixedNoise PairNoise
open scoped Topology

open GraphEnergy (Mat Upper)
open Sparse (total centered width Kernels growth sizeFactor angularFactor nuSmall nuSharp threshold)

namespace Signed

variable {n : ℕ → ℕ} {K : ∀ k, Op (n k+2)} {X Z : ∀ k, Mat (n k+2)}
    {J Jz δ C η q b β U : ℝ} {t : ℕ → ℝ}

def errorSeq (X Z : ∀ k, Mat (n k+2)) (J Jz : ℝ) :=
  errors (residual X J) (residual Z Jz)

private theorem power_limit {F : ℕ → ℝ} {A r : ℝ} (hn : Tendsto n atTop atTop)
    (hp : ∀ k, 0 ≤ F k) (he : ∀ᶠ k in atTop, F k ≤ A*particles (n k)^r)
    (hq : r < q) :
    Tendsto (fun k => F k/particles (n k)^q) atTop (𝓝 0) := by
  have hl := (tendsto_const_nhds (x:=A)).div_atTop
    ((tendsto_rpow_atTop (sub_pos.mpr hq)).comp (particles_top hn))
  refine squeeze_zero' (Eventually.of_forall fun k =>
    div_nonneg (hp k) (Real.rpow_nonneg (size_pos _).le _)) ?_ hl
  filter_upwards [he] with k hk
  refine (div_le_div_of_nonneg_right hk (Real.rpow_nonneg (size_pos _).le q)).trans_eq ?_
  rw [Function.comp_apply,Real.rpow_sub (size_pos _),div_div_eq_mul_div]

theorem error_nonnegative (X Z : ∀ k, Mat (n k+2)) (J Jz : ℝ) (k : ℕ) :
    0 ≤ errorSeq X Z J Jz k := Angle.error_nonneg _ _

namespace Magnet
variable (h : Magnet X Z J Jz δ C η K)
include h

theorem angular :
    ∀ᶠ k in atTop, errorSeq X Z J Jz k ≤
      angularFactor (width C J Jz) (min η (2/5))*particles (n k)^growth (min η (2/5)) := by
  obtain ⟨ht,hu,_⟩ := Sparse.truncate h.exponent
  filter_upwards [(h.weaken ht (min_le_left _ _)).bonds] with k hk
  simpa only [errorSeq,errors,residual,error,particles,Nat.cast_add,Nat.cast_ofNat] using
    hk.angular h.bound ht.le hu (by omega)

theorem angular_limit (hq : 0 < q) (hu : q ≤ 1/2) (he : 1-η < Sparse.threshold q) :
    Tendsto (fun k => errorSeq X Z J Jz k/particles (n k)^q) atTop (𝓝 0) := by
  refine power_limit h.size (error_nonnegative _ _ _ _) h.angular ?_
  rcases (Sparse.truncate h.exponent).2.2 with ht|ht
  · rw [ht]
    exact (Sparse.growth_threshold h.exponent hu).mpr he
  exact ht.trans hq

theorem small (he : 1-η < nuSmall) : Small n (errorSeq X Z J Jz) := by
  rw [←Sparse.threshold_small] at he
  simpa only [GraphCost.Small,Real.sqrt_eq_rpow] using h.angular_limit (by norm_num) le_rfl he

theorem sharp (he : 1-η < nuSharp) : Sharp n (errorSeq X Z J Jz) := by
  rw [←Sparse.threshold_sharp] at he
  simpa only [Sharp,GraphCost.sixth] using h.angular_limit (by norm_num) (by norm_num) he

theorem endpoint (he : 1-η ≤ nuSharp) : growth (min η (2/5)) ≤ 1/6 := by
  rcases (Sparse.truncate h.exponent).2.2 with ht|ht
  · rw [ht,Sparse.growth_endpoint h.exponent (by norm_num),Sparse.threshold_sharp]
    exact he
  linarith only [ht]

theorem critical_bound (he : 1-η ≤ nuSharp) : Critical n (errorSeq X Z J Jz) := by
  obtain ⟨_,hu,_⟩ := Sparse.truncate h.exponent
  have hc := Sparse.angularFactor_pos (Sparse.width_pos h.bound J Jz).le hu
  refine ⟨_,hc,?_⟩
  filter_upwards [h.angular] with k hk
  rw [abs_of_nonneg (error_nonnegative _ _ _ _ _),GraphCost.sixth,div_le_iff₀
    (Real.rpow_pos_of_pos (size_pos _) _)]
  exact hk.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by unfold particles; linarith only [Nat.cast_nonneg (α:=ℝ) (n k)]) (h.endpoint he)) hc.le)

theorem radial_limit (he : 1-η ≤ nuSharp) :
    Tendsto (fun k => budget (residual X J) (residual Z Jz) k/scale (n k)^2)
      atTop (𝓝 0) := by
  obtain ⟨ht,hu,_⟩ := Sparse.truncate h.exponent
  have hs : ∀ᶠ k in atTop, budget (residual X J) (residual Z Jz) k ≤
      sizeFactor (width C J Jz) (min η (2/5))*particles (n k)^(1-2*min η (2/5)) := by
    filter_upwards [(h.weaken ht (min_le_left _ _)).bonds] with k hk
    simpa only [budget,residual,particles,Nat.cast_add,Nat.cast_ofNat] using
      hk.size h.bound ht.le hu (by omega)
  simp only [Mixed.scale_square]
  apply power_limit h.size (fun _ => (GraphEnergy.cost_pos _ _ _).le) hs
  have hj := h.endpoint he
  rw [Sparse.growth] at hj
  linarith only [hj,pow_lt_pow_left₀ hu ht.le (by decide : (2:ℕ)≠0)]

end Magnet

end Signed

end Squeezing.GraphSpin.Angle
