module

public import Squeezing.VelocityPointerContrast

@[expose] public section

/-!
# Exact transversality without spin inversion symmetry

A low-noise predictor B may have nonzero mean. Subtracting
⟨B⟩ X / ⟨X⟩ makes the spin axis exactly transverse before normalizing
it. At macroscopic contrast this increases the root mean square by at
most a constant factor. This step needs no unitary half turn.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

open RotationSpectrum Filter MixedNoise
open scoped Topology

variable {N : ℕ} {σ : Op N} {a g : ℝ}

def tilt (σ : Op N) (g : ℝ) := mean σ (trial N g) / mean σ (jx N)

def tilted (σ : Op N) (g : ℝ) := trial N g - (tilt σ g:ℂ) • jx N

theorem tilted_star (σ : Op N) (g : ℝ) : star (tilted σ g) = tilted σ g := by
  have hx : star (jx N) = jx N :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr jx_symmetric
  have hy : star (jy N) = jy N :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (transverse_symmetric 1 0)
  have hz : star (jz N) = jz N :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (Axial.spin_ladder N).symmetric
  rw [tilted,star_minus,trial,star_minus,star_const,star_const,Complex.star_def,
    Complex.conj_ofReal,Complex.conj_ofReal,hx,hy,hz]

theorem tilted_rms (hn : 0 < N) (h : 0 ≤ σ) (ht : basisTrace σ = 1)
    (ha : 0 < a) (hm : a*N ≤ mean σ (jx N)) (g : ℝ) :
    Ward.prepared σ (tilted σ g) ≤ (1+1/(2*a))*Ward.prepared σ (trial N g) := by
  have hN := volume_pos hn
  have hx : 0 < mean σ (jx N) := (mul_pos ha hN).trans_le hm
  have he : |tilt σ g| ≤ Ward.prepared σ (trial N g) / (a*N) := by
    rw [tilt,abs_div,abs_of_pos hx]
    exact (div_le_div_of_nonneg_right (prepared_mean h ht) hx.le).trans
      (div_le_div_of_nonneg_left Ward.prepared_nonneg (by positivity) hm)
  refine (Ward.prepared_sub h).trans ?_
  rw [Ward.prepared_smul h,Complex.norm_real,Real.norm_eq_abs,add_mul,one_mul]
  refine add_le_add_right ((mul_le_mul he ((prepared_le_norm h ht).trans (jx_norm N))
    Ward.prepared_nonneg (div_nonneg Ward.prepared_nonneg (by positivity))).trans_eq ?_) _
  field_simp

def unitFactor (d g : ℝ) := (Real.sqrt (d^2+g^2+1))⁻¹

theorem factor_unit (d g : ℝ) :
    (-unitFactor d g*d)^2 + (unitFactor d g*g)^2 + (-unitFactor d g)^2 = 1 := by
  rw [mul_pow,neg_sq,mul_pow]
  have he : unitFactor d g ^ 2 * (d^2+g^2+1) = 1 := by
    rw [unitFactor,inv_pow,Real.sq_sqrt (by positivity),inv_mul_cancel₀ (by positivity)]
  linarith only [he]

theorem unit_factor_le (d g : ℝ) : |unitFactor d g| ≤ 1 := by
  have h : 1 ≤ Real.sqrt (d^2+g^2+1) :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_left (by positivity))
  rw [unitFactor,abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt (d^2+g^2+1))⁻¹)]
  exact inv_le_one_of_one_le₀ h

theorem tilted_transverse (hm : 0 < mean σ (jx N)) (g p : ℝ) :
    (-p*tilt σ g)*mean σ (jx N) + p*g*mean σ (jy N) + (-p)*mean σ (jz N) = 0 := by
  rw [tilt,trial,mean_sub,mean_scale]
  field_simp
  ring

theorem tilted_form (σ : Op N) (g p : ℝ) :
    ((↑(-p*tilt σ g):ℂ) • jx N) + transverse N (p*g) (-p) = (p:ℂ) • tilted σ g := by
  rw [HybridCasimir.transverse_split,tilted,trial,jy]
  push_cast
  module

theorem tilted_noise (h : 0 ≤ σ) (g : ℝ) :
    noise σ ((unitFactor (tilt σ g) g : ℂ) • tilted σ g) ≤
      Ward.prepared σ (tilted σ g) ^ 2 := by
  let p := unitFactor (tilt σ g) g
  have he : star ((p:ℂ) • tilted σ g) = (p:ℂ) • tilted σ g := by
    rw [star_const,tilted_star,Complex.star_def,Complex.conj_ofReal]
  refine (sub_le_self _ (sq_nonneg _)).trans ?_
  change mean σ (((p:ℂ) • tilted σ g)^2) ≤ _
  rw [sq,←he]
  conv_lhs => arg 2; arg 2; rw [he]
  rw [←Ward.prepared_sq h,Ward.prepared_smul h,Complex.norm_real,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) Ward.prepared_nonneg)
    (mul_le_of_le_one_left Ward.prepared_nonneg (unit_factor_le _ _)) 2

def squeezeCost (a x : ℝ) := ((1+1/(2*a))*x/a)^2

theorem rescale_cost (hn : 0 < N) (h : 0 ≤ σ) (ha : 0 < a) (g : ℝ) :
    (N:ℝ)*((1+1/(2*a))*Ward.prepared σ (trial N g))^2 =
      squeezeCost a (Ward.prepared σ ((↑((Real.sqrt N)⁻¹):ℂ) • trial N g))*(a*N)^2 := by
  have hN := volume_pos hn
  have hr := Real.sqrt_pos.mpr hN
  rw [squeezeCost,Ward.prepared_smul h,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr)]
  field_simp
  rw [Real.sq_sqrt hN.le]
  ring

theorem trial_witness (hn : 0 < N) (h : 0 ≤ σ) (ht : basisTrace σ = 1)
    (ha : 0 < a) (hm : a*N ≤ mean σ (jx N)) (g : ℝ) :
    Witness σ (squeezeCost a (Ward.prepared σ ((↑((Real.sqrt N)⁻¹):ℂ) • trial N g))) := by
  have hN := volume_pos hn
  have hx : 0 < mean σ (jx N) := (mul_pos ha hN).trans_le hm
  let p := unitFactor (tilt σ g) g
  refine ⟨by positivity,-p*tilt σ g,p*g,-p,factor_unit _ _,tilted_transverse hx _ _,?_⟩
  rw [tilted_form]
  have hb := (tilted_noise h g).trans (pow_le_pow_left₀ Ward.prepared_nonneg
    (tilted_rms hn h ht ha hm g) 2)
  refine (mul_le_mul_of_nonneg_left hb hN.le).trans ?_
  rw [rescale_cost hn h ha]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact (pow_le_pow_left₀ (by positivity) hm 2).trans
    ((le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _)))

end Squeezing.Velocity.Pointer
