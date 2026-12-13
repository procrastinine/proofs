module

public import Squeezing.GraphEnergyGaussianSeedAxes

@[expose] public section

/-!
# Removing exact centering from the witness obstruction

Write a transverse direction in the laboratory frame. Its x component
is fixed by orthogonality to the mean spin. The cost of dropping this
component is bounded by the normalized mean charge and mean transverse
velocity. The estimate applies to every transverse direction.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer.Seed
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

open MixedNoise FieldRotation
variable {N : ℕ} {ρ : Op N} {a v w p q : ℝ}


theorem drop_x (hn : 0 < N) (h : 0 ≤ ρ) (ht : basisTrace ρ = 1)
    (hp : a*mean ρ (jx N)+v*mean ρ (jy N)+w*mean ρ (jz N)=0)
    (hc : (N:ℝ) * noise ρ (FieldRotation.spin a v w) ≤
      q * (mean ρ (jx N)^2 + mean ρ (jy N)^2 + mean ρ (jz N)^2)) :
    secondY ρ*v^2 + 2*MixedNoise.cross ρ*v*w + secondZ ρ*w^2 ≤ 8*|q|+2*a^2*N := by
  let S := FieldRotation.spin (N:=N) a v w
  have hN := volume_pos hn
  have hS : star S = S :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (FieldGround.spin_symmetric _ _ _ _)
  have he : mean ρ S = 0 := by
    rw [show S = FieldRotation.spin a v w from rfl,mean_spin,transverse_mean,←add_assoc]
    exact hp
  have hz : Ward.prepared ρ S ^ 2 ≤ |q| * N := by
    change (N:ℝ) * noise ρ S ≤ _ at hc
    rw [noise,he,zero_pow (by decide : 2 ≠ 0),sub_zero] at hc
    rw [prepared_sq h,hS,←sq]
    apply le_of_mul_le_mul_left _ hN
    refine hc.trans ((mul_le_mul (le_abs_self _) (mean_cap h ht)
      (by positivity) (abs_nonneg _)).trans_eq ?_)
    ring
  have hx : Ward.prepared ρ ((a:ℂ) • jx N) ≤ |a| * (N/2) := by
    rw [prepared_smul h,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((prepared_le_norm h ht).trans (jx_norm _)) (abs_nonneg _)
  have hy : Ward.prepared ρ (transverse N v w) ≤
      Ward.prepared ρ S + Ward.prepared ρ ((a:ℂ) • jx N) := by
    have hh := Ward.prepared_sub (A:=S) (B:=(a:ℂ) • jx N) h
    rwa [show S = (a:ℂ) • jx N + transverse N v w from rfl,add_sub_cancel_left] at hh
  have hd : star (transverse N v w) = transverse N v w :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (transverse_symmetric _ _)
  have hf := pow_le_pow_left₀ Ward.prepared_nonneg hy 2
  rw [prepared_sq h,hd,←sq] at hf
  have hw := pow_le_pow_left₀ Ward.prepared_nonneg hx 2
  rw [mul_pow,sq_abs] at hw
  rw [←transverse_normalized,div_mul_eq_mul_div,div_le_iff₀ hN]
  linarith only [hz,hw,hf,sq_nonneg (Ward.prepared ρ S-Ward.prepared ρ ((a:ℂ) • jx N))]

def biasCost (ρ : Op N) (s p : ℝ) :=
  ((s*mean ρ (jy N)/Real.sqrt N)^2 + (mean ρ (jz N)/Real.sqrt N)^2)/p^2

theorem tilt_bound (hn : 0 < N) (hp : 0 < p) (hx : p ≤ mean ρ (jx N) / N)
    (he : a*mean ρ (jx N)+v*mean ρ (jy N)+w*mean ρ (jz N)=0) (s : ℝ) :
    a^2*N*s^2 ≤ biasCost ρ s p * (v^2+(s*w)^2) := by
  have hN := volume_pos hn
  have hh := pow_le_pow_left₀ hp.le hx 2
  have ht := mul_le_mul_of_nonneg_left hh (sq_nonneg (a*s))
  rw [←mul_pow,←mul_pow] at ht
  have hd : a*s*(mean ρ (jx N)/N) =
      -(v*(s*mean ρ (jy N))+(s*w)*mean ρ (jz N))/N := by
    rw [←mul_div_assoc]
    congr 1
    linear_combination s*he
  rw [hd,div_pow,neg_sq] at ht
  have hu := (le_div_iff₀ (sq_pos_of_pos hN)).mp ht
  rw [biasCost,div_pow,div_pow,Real.sq_sqrt hN.le,←add_div,div_div,
    div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [hu,sq_nonneg (v*mean ρ (jz N)-(s*w)*(s*mean ρ (jy N)))]


end Squeezing.Velocity.Pointer.Seed
