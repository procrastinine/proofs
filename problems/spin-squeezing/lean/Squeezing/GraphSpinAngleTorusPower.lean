module

public import Squeezing.GraphSpinAngleFamilyReadout
public import Squeezing.GraphSpinAngleTorus
public import Squeezing.GraphEnergyTorusPower

@[expose] public section

/-!
# Squeezing and optimal times in the pure power-law XXZ magnet
-/

noncomputable section
namespace Squeezing.GraphSpin.Angle
open ChainOperators GraphDynamics GraphCost GuardHilbert OAT CubicTime Filter
  Conjecture MixedNoise PairNoise
open scoped Topology

open GraphEnergy.Torus (Point Magnet bonds interaction literal strength_limit
  extra extra_top label power series power_symmetric)
open Sparse (angular nuSharp nuSmall)
variable {d : ℕ} {n L : ℕ → ℕ} [∀ k, NeZero (L k)] {p J Jz C : ℝ}
    {K : ∀ k, Op (n k+2)} {t : ℕ → ℝ}

theorem sharp_radial (hd : 0 < d) (hp : p ≤ nuSharp*d) :
    2*p < d*(1+2/3) := by
  have hh : 4/3 < Real.sqrt (8/3) :=
    lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
      (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have ht : nuSharp < 5/6 := by rw [nuSharp]; linarith only [hh]
  have ha := hp.trans_lt (mul_lt_mul_of_pos_right ht (by exact_mod_cast hd : (0:ℝ)<d))
  linarith only [ha]

theorem Torus.cubic (h : Magnet d p J Jz K) (e : ∀ k, Fin (n k+2) ≃ Point d (L k))
    (hp : p ≤ nuSharp*d) (hA : ∀ k, (interaction e p J Jz K k).toLinearMap.IsSymmetric) :
    cubicReadout (GraphCost.sample h.size hA) := by
  obtain ⟨b,hb,hg⟩ := h.graphs e
  have he := Sparse.angular_critical e h.dim h.exponent hp h.axial h.easy.le
  have hr := strength_limit e h.size h.dim h.exponent h.range h.axial h.easy.le
    (by norm_num : (0:ℝ)<2/3) (sharp_radial h.dim hp)
  simp only [←Mixed.scale_square] at hr
  apply Angle.cubic hg (sub_pos.mpr h.easy).ne' he hr hA
  rw [hb,literal]

namespace Power

private theorem small_range (hd : 0 < d) (h : p < nuSmall*d) : p < d := by
  rw [←Sparse.threshold_small] at h
  exact Sparse.threshold_range hd le_rfl h.le

private theorem sharp_range (hd : 0 < d) (h : p ≤ nuSharp*d) : p < d := by
  rw [←Sparse.threshold_sharp] at h
  exact Sparse.threshold_range hd (by norm_num) h

variable (hd : 0 < d) (hp : 0 ≤ p)
include hp

theorem scalable (h : p < nuSmall*d) (hz : 0 ≤ Jz) (hJ : Jz < J) :
    ∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, squeezeWitness (Protection.schrodinger (power hd p J Jz k)
        (scale (extra d k)) (plusX (extra d k+2))) (q k) :=
  Torus.scalable (Magnet.zero (extra_top hd) hd hp (small_range hd h) hz hJ) (label hd) h

theorem xy_scalable (h : p < nuSmall*d) (hJ : 0 < J) :
    ∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, squeezeWitness (Protection.schrodinger (power hd p J 0 k)
        (scale (extra d k)) (plusX (extra d k+2))) (q k) :=
  scalable hd hp h le_rfl hJ

theorem critical (h : p ≤ nuSharp*d) (hz : 0 ≤ Jz) (hJ : Jz < J) {b : ℝ} (hb : 0 < b) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k in atTop, squeezeWitness
      (Protection.schrodinger (power hd p J Jz k) (b*scale (extra d k)) (plusX (extra d k+2)))
      (D/particles (extra d k)^(2/3:ℝ)) :=
  Torus.critical (Magnet.zero (extra_top hd) hd hp (sharp_range hd h) hz hJ) (label hd) h hb

theorem cubic (h : p ≤ nuSharp*d) (hz : 0 ≤ Jz) (hJ : Jz < J) :
    cubicReadout (series hd p J Jz) :=
  Torus.cubic (Magnet.zero (extra_top hd) hd hp (sharp_range hd h) hz hJ)
    (label hd) h (power_symmetric hd p J Jz)

theorem critical_minimum (h : p ≤ nuSharp*d) (hz : 0 ≤ Jz) (hJ : Jz < J) (hc : 0 < C) :
    ∃ q D : ℝ, 0 < q ∧ 0 < D ∧ ∀ᶠ k in atTop,
      q ≤ particles (extra d k)^(2/3:ℝ)*best (quench (power hd p J Jz k)) C ∧
      particles (extra d k)^(2/3:ℝ)*best (quench (power hd p J Jz k)) C ≤ D :=
  Torus.critical_minimum (Magnet.zero (extra_top hd) hd hp (sharp_range hd h) hz hJ)
    (label hd) h hc

theorem minimum (h : p < nuSharp*d) (hz : 0 ≤ Jz) (hJ : Jz < J) (hc : 0 < C) :
    Tendsto (fun k => particles (extra d k)^(2/3:ℝ)*best
      (quench (power hd p J Jz k)) C) atTop (𝓝 ((3:ℝ)^(2/3:ℝ)/2)) :=
  Torus.minimum (Magnet.zero (extra_top hd) hd hp (sharp_range hd h.le) hz hJ)
    (label hd) h hc

theorem optimizer (h : p < nuSharp*d) (hz : 0 ≤ Jz) (hJ : Jz < J) (hc : 0 < C)
    (ht : ∀ᶠ k in atTop, t k ∈ times (extra d k) C)
    (hs : Tendsto (fun k => Mixed.cost (quench (power hd p J Jz k) (t k)) /
      best (quench (power hd p J Jz k)) C) atTop (𝓝 1)) :
    Tendsto (fun k => t k/scale (extra d k)) atTop (𝓝 (2*(3:ℝ)^(1/6:ℝ)/(J-Jz))) :=
  Torus.optimizer (Magnet.zero (extra_top hd) hd hp (sharp_range hd h.le) hz hJ)
    (label hd) h hc ht hs

theorem law (h : p < nuSharp*d) (hz : 0 ≤ Jz) (hJ : Jz < J) (ht : Tendsto t atTop atTop)
    (he : Tendsto (fun k => t k/Real.sqrt (particles (extra d k))) atTop (𝓝 0)) :
    Tendsto (fun k => Mixed.cost (quench (power hd p J Jz k) (t k)) /
      target (extra d k) ((J-Jz)*t k/2) 0) atTop (𝓝 1) :=
  Torus.law (Magnet.zero (extra_top hd) hd hp (sharp_range hd h.le) hz hJ)
    (label hd) h ht he

end Power

end Squeezing.GraphSpin.Angle
