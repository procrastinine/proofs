module

public import Squeezing.GraphEnergyUniformPressure
public import Squeezing.GraphEnergySharpTransport

@[expose] public section

/-!
# Controlling the tilt of the input logarithm
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

variable {N : ℕ} {P x y z W : Mat N} {A : Single}
  {J Jz β m c u v r a b t w q z₀ δ η D κ : ℝ}
open GraphDynamics Layer.Thermal
open ProductEnergy (rms spinLog)
open WeightedTorque (bracket bracket_norm ad_scale_left)
variable {B : Single} {γ : ℝ}

def origin (N : ℕ) (u m : ℝ) :=
  spinLog N (u*m) + ((N*pressure u m:ℝ):ℂ) • (1:Op N)

theorem origin_mean (hm : Phase u m) (N : ℕ) :
    mean (state N (2*m) 0) (origin N u m) = N*u*m^2 := by
  obtain ⟨d⟩ := product_log_frame N hm
  rw [origin,mean_add,mean_scale,spinLog,mean_sub,mean_scale,mean_scale,mean_one d.trace,
    product_meanX,pressure]
  ring

theorem origin_ad (hm : Phase u m) (hb : Axis B) (i : Fin N) :
    ‖ad (localOp B i) (origin N u m)‖ ≤ 4*u*m := by
  have hu := hm.positive
  have hp := hm.bounds.1
  have hh : ad (localOp B i) (origin N u m) = ((-4*u*m:ℝ):ℂ) • bracket X B i := by
    rw [twice_site,ad_scale_left,origin,spinLog]
    simp only [map_add,map_sub,map_smul,ad_spin,ad_one]
    push_cast
    module
  rw [hh,norm_smul,Complex.norm_real,Real.norm_eq_abs,neg_mul,neg_mul,abs_neg,abs_of_nonneg
    (by positivity : 0 ≤ 4*u*m)]
  exact mul_le_of_le_one_right (by positivity) (bracket_norm x_axis hb i)

theorem origin_moment (hm : Phase u m) (N : ℕ) :
    rms (state N (2*m) 0) (origin N u m) ≤ 6*u*(1+N*m^2) := by
  have hu := hm.positive
  have hp : 0 ≤ 2*m := by linarith only [hm.bounds.1]
  have hq : 2*m ≤ 1 := by linarith only [hm.bounds.2]
  have hs : (origin N u m).toLinearMap.IsSymmetric :=
    ((scalar_symmetric (FieldGround.x_symmetric N) _).sub (scalar_symmetric (self_one N) _)).add
      (scalar_symmetric (self_one N) _)
  have ht := DiffuseSpin.poincare_norm hp hq hs
  rw [origin_mean hm] at ht
  have h₀ := ht.trans (Finset.sum_le_sum fun i _ => add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) (origin_ad hm x_axis i) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (origin_ad hm z_axis i) 2))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h₀
  apply (sq_le_sq₀ Ward.prepared_nonneg (by positivity)).mp
  linarith only [h₀,sq_nonneg u,sq_nonneg ((N:ℝ)*u*m^2),
    mul_nonneg (Nat.cast_nonneg N : 0 ≤ (N:ℝ)) (sq_nonneg (u*m))]

theorem discount_norm {G : Op N} {σ : Op N} (d : Density σ)
    (hu : 0 < u) (hk : 0 < κ) (hv : κ ≤ u)
    (hb : κ*(1+N*m^2) ≤ 1)
    (ho : rms σ (origin N u m) ≤ 6*u*(1+N*m^2))
    (he : rms σ (origin N u m - G) ≤ 9*u*r) (hr : 1 ≤ r) :
    rms σ (origin N u m - ((1-κ/u:ℝ):ℂ) • G) ≤ (9*u+6)*r := by
  have hκ : 0 < κ/u := div_pos hk hu
  have hκ' : 0 ≤ 1-κ/u := sub_nonneg.mpr ((div_le_one hu).mpr hv)
  have ht : origin N u m - ((1-κ/u:ℝ):ℂ) • G =
      ((1-κ/u:ℝ):ℂ) • (origin N u m - G) + ((κ/u:ℝ):ℂ) • origin N u m := by
    rw [Complex.ofReal_sub,Complex.ofReal_one]
    module
  rw [ht,rms]
  apply (Ward.prepared_add d.positive).trans
  rw [Ward.prepared_smul d.positive,Ward.prepared_smul d.positive,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hκ',
    abs_of_pos hκ]
  have hx := mul_le_of_le_one_left (Ward.prepared_nonneg (σ:=σ) (A:=origin N u m - G))
    (show 1-κ/u ≤ 1 by linarith only [hκ])
  have hy : κ/u*(6*u*(1+N*m^2)) ≤ 6 := by
    rw [show κ/u*(6*u*(1+N*m^2))=6*(κ*(1+N*m^2)) by field_simp]
    linarith only [hb]
  unfold rms at he ho
  linarith only [hx,he,hr,hy,mul_le_mul_of_nonneg_left ho hκ.le]

end Squeezing.GraphEnergy.Sharp
