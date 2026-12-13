module

public import Squeezing.GraphEnergyMeanVariance

@[expose] public section

/-!
# Concentration of the squared transverse order parameter

The charge has a deterministic operator norm bound. Its second moment
therefore suffices to remove the axial component from the concentration
of the Casimir. The result is convergence in mean square, including for
arbitrary observation times.
-/

noncomputable section
namespace Squeezing.GraphEnergy.MeanField
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open Filter GraphDynamics Layer.Thermal
open scoped Topology
variable {N : ℕ} {ρ : Op N} {u v m c β J Jz : ℝ}

def radiusError (N : ℕ) (m : ℝ) : Op N :=
  planar N - (((N:ℝ)^2*m^2:ℝ):ℂ) • (1:Op N)

theorem radiusError_eq (N : ℕ) (m : ℝ) :
    radiusError N m = spinError N m - (jz N)^2 := by
  rw [radiusError,spinError,show casimir N = planar N + (jz N)^2 from rfl]
  abel

theorem radiusError_symm (N : ℕ) (m : ℝ) :
    (radiusError N m).toLinearMap.IsSymmetric := by
  rw [radiusError_eq]
  apply (spinError_symm N m).sub
  intro x y
  have h := FieldGround.z_symmetric N
  exact (h (jz N x) y).trans (h x (jz N y))

theorem hermitian_form_sq {A : Op N} (ha : A.toLinearMap.IsSymmetric) (v : Space N) :
    expval (A^2) v = ‖A v‖^2 := by
  rw [sq]
  exact Ward.expval_square ha v

theorem radius_form (v : Space N) (m : ℝ) :
    expval ((radiusError N m)^2) v ≤
      2*expval ((spinError N m)^2) v + (N:ℝ)^2/2*expval ((jz N)^2) v := by
  have hz : ‖jz N‖ ≤ N/2 := by
    rw [←PathQuench.transverse_z]
    exact transverse_norm N 0 1 (by norm_num)
  rw [hermitian_form_sq (radiusError_symm _ _),hermitian_form_sq (spinError_symm _ _),
    ChargeTorque.z_square,radiusError_eq,sub_apply,sq (jz N),mul_apply_eq_comp]
  have ht := (jz N).le_opNorm (jz N v)
  have hh := (norm_sub_le (spinError N m v) (jz N (jz N v))).trans
    (add_le_add_right (ht.trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))) _)
  apply (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans
  linarith only [sq_nonneg (‖spinError N m v‖ - N/2*‖jz N v‖)]

theorem radius_variance (d : Density ρ) (m : ℝ) :
    0 ≤ mean ρ ((radiusError N m)^2) ∧
      mean ρ ((radiusError N m)^2) ≤
        2*mean ρ ((spinError N m)^2) + (N:ℝ)^2/2*mean ρ ((jz N)^2) := by
  constructor
  · rw [d.diagonal]
    refine Finset.sum_nonneg fun i _ => mul_nonneg (d.p_nonneg i) ?_
    rw [hermitian_form_sq (radiusError_symm _ _)]
    exact sq_nonneg _
  rw [d.diagonal,d.diagonal,d.diagonal,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  linarith only [mul_le_mul_of_nonneg_left (radius_form (d.basis i) m) (d.p_nonneg i)]

variable {n : ℕ → ℕ} {P : ∀ k, Mat (n k)} {σ : ∀ k, Op (n k)} {r : ℕ → ℝ}

theorem radius_via_spin (hd : ∀ᶠ k in atTop, Density (σ k))
    (hn : Tendsto (fun k => (n k:ℝ)) atTop atTop)
    (hs : Tendsto (fun k => mean (σ k) ((spinError (n k) m)^2)/(n k:ℝ)^4) atTop (𝓝 0))
    (hq : Tendsto (fun k => mean (σ k) ((jz (n k))^2)/(n k:ℝ)^2) atTop (𝓝 0)) :
    Tendsto (fun k => mean (σ k) ((radiusError (n k) m)^2)/(n k:ℝ)^4) atTop (𝓝 0) := by
  have ht := (hs.const_mul 2).add
    (hq.div_const 2)
  rw [mul_zero,zero_div,zero_add] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [hd] with k hk
    exact div_nonneg (radius_variance hk m).1 (by positivity)
  filter_upwards [hd,hn.eventually (eventually_gt_atTop 0)] with k hk hn
  apply (div_le_div_of_nonneg_right (radius_variance hk m).2 (by positivity : 0 ≤ (n k:ℝ)^4)).trans_eq
  field_simp

theorem Optimal.radius_concentration (h : Optimal P σ u v m) (g : Diffuse P c)
    (hm : Phase u m) (hc : 0 < c) (hv : 0 ≤ v) (hu : v < u) :
    Tendsto (fun k => mean (σ k) ((radiusError (n k) m)^2)/(n k:ℝ)^4) atTop (𝓝 0) :=
  radius_via_spin h.density g.sizes (h.spin_concentration g hm hc hv hu)
    (h.charge_limit g hm hv hu)

end Squeezing.GraphEnergy.MeanField
