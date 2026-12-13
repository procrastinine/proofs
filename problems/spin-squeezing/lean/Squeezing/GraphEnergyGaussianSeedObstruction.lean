module

public import Squeezing.GraphEnergyGaussianSeedTilt

@[expose] public section

/-!
# A determinant obstruction for tilted measurements

The laboratory mean may be tilted away from x. If its normalized y and z
components vanish, the determinant of the scaled second-moment matrix
must still vanish whenever a spin witness has cost tending to zero.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer.Seed
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

open MixedNoise
variable {N : ℕ} {ρ : Op N} {p q s : ℝ}

def obstruction (q b : ℝ) := 8*|q| * (1+b) + 2*b

theorem direction_scale {N a s b v w : ℝ} (hN : 1 ≤ N)
    (hs : s ≤ 1) (hp : 0 < s) (hu : a^2+v^2+w^2 = 1)
    (hb : a^2*N*s^2 ≤ b*(v^2+(s*w)^2)) :
    s^2 ≤ (1+b)*(v^2+(s*w)^2) := by
  have hm := mul_le_mul_of_nonneg_right hN (sq_nonneg (a*s))
  have ht := mul_le_mul_of_nonneg_right (pow_le_one₀ hp.le hs (n:=2)) (sq_nonneg v)
  linear_combination hb + hm + ht - s^2*hu

theorem gram_bound {A B C E v w : ℝ} (hAC : 0 ≤ A + C) (hp : 0 < v^2+w^2)
    (hh : C*v^2 + 2*B*v*w + A*w^2 ≤ E*(v^2+w^2)) :
    A*C-B^2 ≤ (A+C)*E := by
  apply le_of_mul_le_mul_right _ hp
  have hu := mul_le_mul_of_nonneg_left hh hAC
  linear_combination hu + sq_nonneg (C*v+B*w) + sq_nonneg (B*v+A*w)

theorem obstruction_bound (hn : 0 < N) (h : 0 ≤ ρ) (ht : basisTrace ρ = 1)
    (hp : 0 < p) (hx : p ≤ mean ρ (jx N) / N) (hs : 0 < s) (hu : s ≤ 1)
    (hw : Witness ρ q) :
    secondZ ρ * (s^2 * secondY ρ) - (s*MixedNoise.cross ρ)^2 ≤
      (secondZ ρ + s^2 * secondY ρ) * obstruction q (biasCost ρ s p) := by
  obtain ⟨_,a,v,w,hunit,he,hc⟩ := hw
  have hb := tilt_bound hn hp hx he s
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hd := direction_scale hn' hu hs hunit hb
  have hpos : 0 < v^2+(s*w)^2 := by
    have hh := (sq_pos_of_pos hs).trans_le hd
    exact pos_of_mul_pos_right hh (by unfold biasCost;positivity)
  have hy : 0 ≤ secondY ρ := by
    have hh := mean_star_mul_nonneg h (jy N)
    rw [y_star,←sq] at hh
    unfold secondY
    exact mul_nonneg (by positivity) hh
  have hz : 0 ≤ secondZ ρ := by
    have hh := mean_star_mul_nonneg h (jz N)
    rw [z_star,←sq] at hh
    unfold secondZ
    exact mul_nonneg (by positivity) hh
  refine gram_bound (by positivity) hpos ?_
  have hf := mul_le_mul_of_nonneg_right (drop_x hn h ht he hc) (sq_nonneg s)
  have hg := mul_le_mul_of_nonneg_left hd (abs_nonneg q)
  unfold obstruction
  linear_combination hf + 2*hb + 8*hg


end Squeezing.Velocity.Pointer.Seed
