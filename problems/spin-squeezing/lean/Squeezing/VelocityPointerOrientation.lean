module

public import Squeezing.VelocityPointerSpin

@[expose] public section

/-!
# Absolute and phase accuracy in spin units

When the radius normalization is m, both phase and radial errors are
at most 52/(m √N). The error bound on the unnormalized spin does not
depend on the ordered radius.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

open RotationSpectrum

variable {N : ℕ} {H A S σ : Op N} {m β : ℝ}

theorem scale_absolute (w : Absolute A S) (hm : 0 < m) :
    Absolute ((m:ℂ) • A) ((m:ℂ) • S) := by
  constructor
  · apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
    refine ⟨LinearMap.IsSymmetric.smul (Complex.conj_ofReal m) w.symmetric,fun v => ?_⟩
    have hp := ContinuousLinearMap.nonneg_iff_isPositive.mp w.positive
    change 0 ≤ (inner ℂ ((m:ℂ) • S v) v).re
    rw [inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul]
    exact mul_nonneg hm.le (hp.re_inner_nonneg_left _)
  rw [star_const,Complex.star_def,Complex.conj_ofReal,scalar_mul,scalar_mul,mul_scalar,
    mul_scalar,w.square]

theorem radial_prepared (hσ : 0 ≤ σ) (w : Absolute A S) :
    Ward.prepared σ (S-1) ≤ Ward.prepared σ (1-star A*A) := by
  have he : (S+1)*(S-1) = -(1-star A*A) := by
    rw [add_mul,mul_sub,mul_one,one_mul,w.square]
    abel
  have hs : star (S+1) = S+1 := by rw [star_plus,w.star_eq,star_one]
  obtain ⟨V,_,hv⟩ := prepared_factor hσ
  rw [hv,hv,←hs_star]
  refine (hs_shift w.positive).trans_eq ?_
  rw [←hs_star (A:=_*_),star_mul,star_star,hs,←mul_assoc,he]
  let b := EuclideanSpace.basisFun (Exchange.Config N) ℂ
  apply (sq_eq_sq₀ hs_nonneg hs_nonneg).mp
  simp only [hs_basis b,mul_apply_eq_comp,neg_apply,norm_neg]

theorem spin_loss (hn : 0 < N) :
    loss (spinX N) (spinY N) (width (Real.sqrt N)) ≤ 432 / Real.sqrt N ^ 2 := by
  apply (loss_bound (spinX_local le_rfl hn) (spinY_local le_rfl hn)
    (spacing_large hn)).trans_eq
  norm_num [lossBound]

theorem alignment_cost (hn : 0 < N) (hm : 0 < m) (hσ : 0 ≤ σ)
    (h : Ward.prepared σ ((m:ℂ) • A) ^ 2 ≤
      6*loss (spinX N) (spinY N) (width (Real.sqrt N))) :
    Ward.prepared σ A ≤ (52 / m) / Real.sqrt N := by
  have hr := zero_lt_one.trans_le (spacing_large hn)
  rw [prepared_smul hσ,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm] at h
  have he : m * Ward.prepared σ A ≤ 52 / Real.sqrt N := by
    apply (sq_le_sq₀ (mul_nonneg hm.le Ward.prepared_nonneg) (by positivity)).mp
    refine h.trans ((mul_le_mul_of_nonneg_left (spin_loss hn)
      (by norm_num : (0:ℝ) ≤ 6)).trans ?_)
    rw [div_pow,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  rw [div_right_comm]
  exact (le_div_iff₀' hm).mpr he

theorem sample_skew (h : H.toLinearMap.IsSymmetric) (hn : 0 < N) (hm : 0 < m) (β : ℝ) :
    Ward.prepared (sample H hn β) (Spin.plane N m - star (Spin.plane N m)) ≤
      (52 / m) / Real.sqrt N := by
  apply alignment_cost hn hm (sample_compatible h hn β).positive
  have he := state_skew h (Axial.spin_ladder N).symmetric (meterX hn) (meterY hn)
    (spin_charge N) (spinX_star N) (spinY_star N) (width (Real.sqrt N)) β
  rw [pair_scale N hm,star_const,Complex.star_def,Complex.conj_ofReal,←scalar_sub] at he
  exact he.trans (mul_le_mul_of_nonneg_right (by norm_num) (loss_nonneg _ _ _))

theorem sample_oriented (h : H.toLinearMap.IsSymmetric) (hn : 0 < N) (hm : 0 < m)
    (w : Absolute (Spin.plane N m) S) (β : ℝ) :
    Ward.prepared (sample H hn β) (Spin.plane N m - S) ≤ (52 / m) / Real.sqrt N := by
  apply alignment_cost hn hm (sample_compatible h hn β).positive
  have hw := scale_absolute w hm
  rw [←pair_scale N hm] at hw
  have he := state_absolute h (Axial.spin_ladder N).symmetric (meterX hn) (meterY hn)
    (spin_charge N) (spinX_star N) (spinY_star N) hw (width (Real.sqrt N)) β
  rw [pair_scale N hm,←scalar_sub] at he
  exact he

theorem sample_center (h : H.toLinearMap.IsSymmetric) (hn : 0 < N) (hm : 0 < m) (β : ℝ) :
    Ward.prepared (sample H hn β) (Spin.plane N m - 1) ≤
      (52 / m) / Real.sqrt N +
      Ward.prepared (sample H hn β) (1-star (Spin.plane N m)*Spin.plane N m) := by
  obtain ⟨S,w⟩ := Absolute.exists_absolute (Spin.plane N m)
  have hs := (sample_compatible h hn β).positive
  have he : Spin.plane N m - 1 = (Spin.plane N m-S)+(S-1) := by abel
  rw [he]
  exact (Ward.prepared_add hs).trans (add_le_add (sample_oriented h hn hm w β)
    (radial_prepared hs w))

theorem correct_center (hσ : 0 ≤ σ) (A : Op N) :
    Ward.prepared σ (correct A - 1) ≤ Ward.prepared σ (A-1) +
      ‖(2:ℂ)⁻¹‖ * (‖A‖ * Ward.prepared σ (1-star A*A)) := by
  have he : correct A - 1 = (A-1) + (2:ℂ)⁻¹ • (A*(1-star A*A)) := by
    rw [correct,factor,mul_add,mul_one,mul_scalar]
    abel
  rw [he]
  refine (Ward.prepared_add hσ).trans (add_le_add_right ?_ _)
  rw [prepared_smul hσ]
  exact mul_le_mul_of_nonneg_left (Ward.prepared_mul hσ) (norm_nonneg _)

end Squeezing.Velocity.Pointer
