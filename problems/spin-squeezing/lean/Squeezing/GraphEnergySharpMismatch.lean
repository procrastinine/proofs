module

public import Squeezing.GraphEnergySharpRows
public import Squeezing.WeightedTorqueLocal
public import Squeezing.DiffuseTorque

@[expose] public section

/-!
# Cancellation in the logarithm of the input state

The derivative of the logarithmic discrepancy replaces each spin field
by its centered value. A product-state Poincaré bound then costs the sum
of the squared bond weights, even when some rows are non-diffuse.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open ProductEnergy (rms spinLog)
open WeightedTorque (bracket bracket_norm ad_bilinear_site ad_disjoint ad_left ad_scale_left)
open Layer.Thermal (pressure)

variable {N : ℕ} {A B : Single} {P : Mat N} {u v m : ℝ} {σ F T : Op N}

def mismatch (P : Mat N) (u v m : ℝ) :=
  spinLog N (u*m) + ((N*pressure u m:ℝ):ℂ) • (1:Op N) - MeanField.coupling P u v

theorem mismatch_symmetric (P : Mat N) (u v m : ℝ) :
    (mismatch P u v m).toLinearMap.IsSymmetric := by
  unfold mismatch spinLog MeanField.coupling
  exact (((scalar_symmetric (FieldGround.x_symmetric N) _).sub (scalar_symmetric (self_one N) _)).add
    (scalar_symmetric (self_one N) _)).sub (V_symmetric _ _ _)

theorem mismatch_mean (h : Regular P 0) (d : Density (state N (2*m) 0)) (u v : ℝ) :
    mean (state N (2*m) 0) (mismatch P u v m) = 0 := by
  rw [mismatch,mean_sub,mean_add,mean_scale,spinLog,mean_sub,mean_scale,mean_scale,
    mean_one d.trace,product_meanX,MeanField.coupling,product_V h,pressure]
  ring

theorem ad_spin (B : Single) (i : Fin N) :
    ad (site B i) (jx N) = -bracket X B i := by
  rw [DiffuseSpin.x_sum,map_sum,Finset.sum_eq_single i]
  · exact ad_left _ _
  · intro j _ hji
    exact ad_disjoint _ _ hji.symm
  simp

theorem ad_one (T : Op N) : ad T 1 = 0 := by
  rw [ad_eq,mul_one,one_mul,sub_self]

theorem ad_pair (h : Regular P 0) (A B : Single) (i : Fin N) :
    ad (site B i) (component A P) =
      -(bracket A B i * row A (P i) + bracket A B i * row A (P i)) := by
  rw [ad_left]
  change -ad (bilinear A A P) (site B i) = _
  rw [ad_bilinear_site h.symm,h.hollow,Complex.ofReal_zero,zero_scale_op,add_zero]

theorem twice_site (B : Single) (i : Fin N) : localOp B i = (2:ℂ) • site B i := by
  rw [site,smul_smul]
  norm_num

theorem ad_mismatch (h : Regular P 0) (u v m : ℝ) (B : Single) (i : Fin N) :
    ad (localOp B i) (mismatch P u v m) =
      ((4*u:ℝ):ℂ) • (bracket X B i * (row X (P i) - (m:ℂ) • (1:Op N))) +
      ((4*u:ℝ):ℂ) • (bracket Y B i * row Y (P i)) +
      ((4*v:ℝ):ℂ) • (bracket Z B i * row Z (P i)) := by
  rw [twice_site,ad_scale_left,mismatch,spinLog,MeanField.coupling,V,
    component_scale,component_scale,component_scale]
  simp only [map_sub,map_add,map_smul,ad_one,ad_spin,ad_pair h,
    mul_sub,GibbsSymmetry.mul_scalar,mul_one]
  push_cast
  module

theorem scaled_bracket (ha : Axis A) (hb : Axis B) (d : Density σ) (i : Fin N)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hvu : v ≤ u) (ht : rms σ T^2 ≤ rowSq P i / 4) :
    rms σ (((4*v:ℝ):ℂ) • (bracket A B i * T)) ≤ 2*u*Real.sqrt (rowSq P i) := by
  have hs : rms σ T ≤ Real.sqrt (rowSq P i)/2 := by
    apply (sq_le_sq₀ Ward.prepared_nonneg (by positivity)).mp
    rw [div_pow,Real.sq_sqrt (rowSq_nonneg P i)]
    exact ht.trans_eq (by ring)
  rw [rms,Ward.prepared_smul d.positive,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 4*v)]
  refine (mul_le_mul_of_nonneg_left (Ward.prepared_mul d.positive) (by positivity)).trans ?_
  have hh := mul_le_of_le_one_left (Ward.prepared_nonneg (σ:=σ) (A:=T)) (bracket_norm ha hb i)
  exact (mul_le_mul (by gcongr : 4*v ≤ 4*u) (hh.trans hs)
    (mul_nonneg (norm_nonneg _) Ward.prepared_nonneg) (by positivity)).trans_eq (by ring)

theorem ad_mismatch_rms (h : Regular P 0) (d : Density (state N (2*m) 0)) (hb : Axis B)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hvu : v ≤ u) (i : Fin N) :
    rms (state N (2*m) 0) (ad (localOp B i) (mismatch P u v m))^2 ≤
      36*u^2*rowSq P i := by
  have hx := scaled_bracket x_axis hb d i hu hu le_rfl (row_x_rms h i d)
  have hy := scaled_bracket y_axis hb d i hu hu le_rfl (row_perp_rms h i d (Or.inl rfl))
  have hz := scaled_bracket z_axis hb d i hu hv hvu (row_perp_rms h i d (Or.inr rfl))
  rw [ad_mismatch h]
  have hh := (Ward.prepared_add d.positive).trans
    (add_le_add ((Ward.prepared_add d.positive).trans (add_le_add hx hy)) hz)
  refine (pow_le_pow_left₀ Ward.prepared_nonneg hh 2).trans ?_
  rw [show 2*u*Real.sqrt (rowSq P i)+2*u*Real.sqrt (rowSq P i)+2*u*Real.sqrt (rowSq P i) =
    6*u*Real.sqrt (rowSq P i) by ring,mul_pow,Real.sq_sqrt (rowSq_nonneg _ _)]
  exact le_of_eq (by ring)

theorem mismatch_sq (h : Regular P 0) (hm : Phase u m) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hvu : v ≤ u) : rms (state N (2*m) 0) (mismatch P u v m)^2 ≤ 72*u^2*frob P := by
  obtain ⟨a⟩ := product_log_frame N hm
  have hp : 0 ≤ 2*m := by linarith only [hm.bounds.1]
  have hq : 2*m ≤ 1 := by linarith only [hm.bounds.2]
  have ht := DiffuseSpin.poincare hp hq (mismatch_symmetric P u v m)
  rw [mismatch_mean h a.density,zero_pow (by decide : 2 ≠ 0),sub_zero] at ht
  refine ht.trans ((Finset.sum_le_sum fun i _ => add_le_add
    (ad_mismatch_rms h a.density x_axis hu hv hvu i)
    (ad_mismatch_rms h a.density z_axis hu hv hvu i)).trans ?_)
  rw [Finset.sum_add_distrib,←Finset.mul_sum]
  change 36*u^2*frob P + 36*u^2*frob P ≤ _
  exact le_of_eq (by ring)

end Squeezing.GraphEnergy.Sharp
