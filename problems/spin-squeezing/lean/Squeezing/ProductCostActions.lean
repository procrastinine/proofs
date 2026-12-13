module

public import Squeezing.ProductCostOptimum
public import Squeezing.ProductEnergyTorque
public import Squeezing.GraphCostProtocol
public import Squeezing.GraphCostReflection
public import Squeezing.DiffuseDetector

@[expose] public section

/-!
# Spin actions in the mixed product

The operators act on a common set of weighted columns. This realizes
the root mean square as a Hilbert space norm, allowing both dynamics
to use the same vector for the conserved charge.
-/

noncomputable section
namespace Squeezing.ProductCost

open ChainOperators Conjecture MixedNoise OAT CubicTime PairNoise Parity
open Mixed hiding output
open Velocity hiding rms
open ProductEnergy Ward
open GraphCost (ideal ideal_symmetric ideal_charge ideal_reflection)
open DiffuseSpin (product_density output output_centered detector detector_sq translate_add)
open scoped InnerProductSpace

variable {N n : ℕ} {H σ : Op N} {p : ℝ}

theorem realize (d : 0 ≤ σ) :
    ∃ T : Op N →L[ℂ] PiLp 2 (fun _ : Exchange.Config N => Space N),
      ∀ A, ‖T A‖ = 2*rms σ A/Real.sqrt N := by
  obtain ⟨V,_,hv⟩ := prepared_factor d
  refine ⟨((2/Real.sqrt N:ℝ):ℂ) • columns V,fun A => ?_⟩
  have he : rms σ A = ‖columns V A‖ := by
    rw [rms,hv,hs_columns (EuclideanSpace.basisFun (Exchange.Config N) ℂ)]
    rfl
  rw [smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),he]
  ring

theorem moments {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (T : Op N →L[ℂ] V) (hT : ∀ A, ‖T A‖ = 2*rms (state N p 0) A/Real.sqrt N)
    (hH : H.toLinearMap.IsSymmetric) (hc : Commute H (jz N)) {t : ℝ}
    (hm : Centered (output H p t)) :
    ‖T (jz N)‖ = 1 ∧ ‖T (translate H (jy N) t)‖^2 = secondY (output H p t) ∧
    fit (T (jz N)) (T (translate H (jy N) t)) = cross (output H p t) := by
  have hi (u v : ℝ) :
      ‖(u:ℂ) • T (translate H (jy N) t) + (v:ℂ) • T (jz N)‖^2 =
      secondY (output H p t)*u^2 + 2*cross (output H p t)*u*v + v^2 := by
    have he : ‖T (translate H (transverse N u v) t)‖ = detector (output H p t) u v := by
      rw [hT,rms_translate hH,detector,output]
    rw [HybridCasimir.transverse_split,translate_add,translate_smul,translate_smul,
      translate_unchanged hH hc,map_add,map_smul,map_smul] at he
    unfold jy
    rw [he,detector_sq hm.positive,transverse_normalized,secondZ_eq hm.size hm.axial,one_mul]
  have h₀ := hi 1 0
  have h₁ := hi 0 1
  have h₂ := hi 1 1
  simp only [Complex.ofReal_one,Complex.ofReal_zero,one_smul,zero_smul,zero_add,add_zero,
    one_pow,zero_pow (by decide : 2 ≠ 0),mul_zero,mul_one] at h₀ h₁ h₂
  refine ⟨?_,h₀,?_⟩
  · exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [h₁,one_pow])
  rw [add_comm (T _),norm_add_sq (𝕜:=ℂ),RCLike.re_to_complex,h₀,h₁] at h₂
  unfold fit
  linarith only [h₂]

theorem ideal_output (n : ℕ) (p a t : ℝ) :
    output (ideal (n+2) a) p t = state (n+2) p (a*t/2/particles n) := by
  have he : propagator (ideal (n+2) a) t = twist (n+2) (a*t/2/particles n) := by
    rw [ideal,twist,propagator,propagator,smul_smul]
    congr 2
    rw [show a*t/2/particles n = t*(a/(2*((n+2:ℕ):ℝ))) by
      rw [particles]; push_cast; field_simp,Complex.ofReal_mul,mul_assoc]
  rw [output,he,twist_product]

theorem ideal_moments (n : ℕ) (hp : 0 ≤ p) (hu : p ≤ 1) (a t : ℝ) :
    magnetization (output (ideal (n+2) a) p t) = polarization n p (a*t/2/particles n) ∧
    secondY (output (ideal (n+2) a) p t) = 1+Mixed.excess n p (a*t/2/particles n) ∧
    cross (output (ideal (n+2) a) p t) = Mixed.shear n p (a*t/2/particles n) := by
  have hw := signs (n+2) hp hu
  have hc (x u v : ℝ) : secondY (state (n+2) p x)*u^2 +
      2*cross (state (n+2) p x)*u*v + secondZ (state (n+2) p x)*v^2 =
      (1+Mixed.excess n p x)*u^2 + 2*Mixed.shear n p x*u*v + v^2 := by
    have hh : mean (state (n+2) p x) ((transverse (n+2) u v)^2) =
        particles n/4*((1+Mixed.excess n p x)*u^2 + 2*Mixed.shear n p x*u*v + v^2) := by
      simpa only [Mixed.noise,mean_transverse,zero_pow (by decide : 2 ≠ 0),sub_zero,state]
        using hw.covariance x u v
    rw [←transverse_normalized,hh,particles]
    push_cast
    field_simp
  rw [ideal_output]
  generalize a*t/2/particles n = x
  refine ⟨?_,?_,?_⟩
  · rw [magnetization,state,hw.mean_x,particles]
    push_cast
    field_simp
  · linarith only [hc x 1 0]
  · linarith only [hc x 1 1,hc x 1 (-1)]

theorem signal_distance (H G : Op N) (hp : 0 ≤ p) (hu : p ≤ 1) (t : ℝ) :
    |magnetization (output H p t) - magnetization (output G p t)| ≤
      2/(N:ℝ)*rms (state N p 0) (translate H (jx N) t - translate G (jx N) t) := by
  have d := product_density N hp hu
  rw [magnetization,magnetization,←mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)/N),
    output,output,mean_dual,mean_dual]
  exact mul_le_mul_of_nonneg_left (prepared_change d.positive d.trace) (by positivity)

end Squeezing.ProductCost
