module

public import Squeezing.PolarizationMinimum

@[expose] public section

/-!
# Polarization at the boundary between vanishing and finite cost
-/

noncomputable section
namespace Squeezing.Polarization
open ChainOperators Mixed MixedNoise OAT CubicTime PairNoise
open GraphCost (compactness particles_top)
open Filter
open scoped Topology


def scaledInput (m : ℕ) (b : ℝ) := b * (particles m)^(1/5:ℝ)

def boundaryTime (m : ℕ) := (particles m)^(2/5:ℝ)

variable {m : ℕ} {b : ℝ}

theorem boundary_pos (m : ℕ) : 0 < boundaryTime m := Real.rpow_pos_of_pos (size_pos _) _

theorem input_pos (m : ℕ) (hb : 0 < b) : 0 < scaledInput m b :=
  mul_pos hb (Real.rpow_pos_of_pos (size_pos _) _)

theorem boundary_sq (m : ℕ) : ((particles m)^(1/5:ℝ)) ^ (2:ℕ) = boundaryTime m := by
  rw [←Real.rpow_mul_natCast (size_pos _).le,boundaryTime]
  norm_num

theorem rad_input (m : ℕ) (hb : 0 ≤ b) :
    radius m b = (scaledInput m b)^(1/3:ℝ)*(particles m)^(1/10:ℝ) := by
  have hn := size_pos m
  rw [radius,scaledInput,Real.sqrt_eq_rpow,Real.mul_rpow hb (by positivity),
    Real.mul_rpow hb (by positivity),mul_assoc,←Real.rpow_mul hn.le,
    ←Real.rpow_mul hn.le,←Real.rpow_add hn]
  norm_num

theorem duration_boundary (m : ℕ) (hb : 0 < b) :
    duration m b / boundaryTime m = ((scaledInput m b)^(1/3:ℝ))⁻¹ := by
  have hn := size_pos m
  rw [duration,rad_input _ hb.le,div_div,mul_assoc,boundaryTime,←Real.rpow_add hn,
    show (1/10:ℝ)+2/5=1/2 by norm_num,Real.sqrt_eq_rpow]
  have := input_pos m hb
  field_simp

theorem coordinate_boundary (m : ℕ) (hb : 0 ≤ b) (s : ℝ) :
    coordinate m b s = s/boundaryTime m*(scaledInput m b)^(1/3:ℝ) := by
  have hn := size_pos m
  rw [coordinate,rad_input _ hb,boundaryTime,Real.sqrt_eq_rpow,
    show (1/2:ℝ)=2/5+1/10 by norm_num,Real.rpow_add hn]
  field_simp

theorem input_factor (m : ℕ) (hb : 0 ≤ b) :
    (factor m b)^(3/10:ℝ) = scaledInput m b := by
  have hn := size_pos m
  rw [factor_eq _ hb,←Real.rpow_mul (by positivity),show (10/3:ℝ)*(3/10)=1 by norm_num,
    Real.rpow_one]
  rfl

variable {n : ℕ → ℕ} {ρ : ∀ k, Op (n k+2)} {p s R : ℕ → ℝ} {K C a : ℝ}

theorem factor_top (hp : ∀ᶠ k in atTop, 0 < p k) :
    Tendsto (fun k => factor (n k) (p k)) atTop atTop ↔
      Tendsto (fun k => scaledInput (n k) (p k)) atTop atTop := by
  constructor
  · intro h
    apply ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/10)).comp h).congr'
    exact hp.mono fun _ hk => input_factor _ hk.le
  intro h
  apply ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 10/3)).comp h).congr'
  exact hp.mono fun _ hk => (factor_eq _ hk.le).symm

theorem boundary_early (hn : Tendsto n atTop atTop) :
    Tendsto (fun k => boundaryTime (n k)/Real.sqrt (particles (n k))) atTop (𝓝 0) := by
  apply ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).comp
    (particles_top hn)).inv_tendsto_atTop.congr
  intro k
  rw [boundaryTime,Real.sqrt_eq_rpow,←Real.rpow_sub (size_pos _),
    show (2/5:ℝ)-1/2=-(1/10) by norm_num,Real.rpow_neg (size_pos _).le]
  rfl

theorem radius_grows (hn : Tendsto n atTop atTop)
    (hs : ∀ᶠ k in atTop, b ≤ scaledInput (n k) (p k)) (hb : 0 < b)
    (hp : ∀ᶠ k in atTop, 0 < p k) :
    Tendsto (fun k => radius (n k) (p k)) atTop atTop := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).comp (particles_top hn)
  apply tendsto_atTop_mono' _ _ (ht.const_mul_atTop (Real.rpow_pos_of_pos hb (1/3:ℝ)))
  filter_upwards [hs,hp] with k hk h₁
  rw [rad_input _ h₁.le]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hb.le hk (by norm_num))
    (Real.rpow_nonneg (size_pos _).le _)

end Squeezing.Polarization
