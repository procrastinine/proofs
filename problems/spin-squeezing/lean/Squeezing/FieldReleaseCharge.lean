module

public import Squeezing.FieldReleaseStates
public import Squeezing.FieldGroundSpin

@[expose] public section

/-!
# Charge readout after release

The charge has constant variance whenever it commutes with the
Hamiltonian after release. Retaining half the original signal
therefore costs at most a factor of four in squared precision.
-/

noncomputable section
namespace Squeezing.FieldRelease

open ChainOperators Conjecture Mixed MixedNoise GuardHilbert TowerIdentity Ward
  Velocity GraphEnergy GraphEnergy.Thermal
open Filter
open scoped Topology InnerProductSpace

variable {N : ℕ} {H X A B σ U : Op N} {h C δ β : ℝ}


open Parity Velocity.Pointer

def chargeCost (σ : Op N) := N * mean σ (jz N ^ 2) / (mean σ (jx N))^2

theorem charge_fixed (hs : H.toLinearMap.IsSymmetric) (hq : Commute H (jz N))
    (σ : Op N) (t : ℝ) :
    Mixed.noise (after H σ t) (jz N) = Mixed.noise σ (jz N) := by
  rw [Mixed.noise,Mixed.noise,conserved hs hq,conserved hs (hq.pow_right 2)]

theorem charge_nonneg (d : Density σ) : 0 ≤ chargeCost σ := by
  have hh := mean_star_mul_nonneg d.positive (jz N)
  have hz : star (jz N) = jz N :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (FieldGround.z_symmetric _)
  rw [hz,←sq] at hh
  unfold chargeCost
  positivity

theorem charge_witness (d : Density σ) (hx : 0 < mean σ (jx N)) (hz : mean σ (jz N) = 0) :
    Witness σ (chargeCost σ) := by
  unfold Witness
  dsimp only
  refine ⟨by positivity,0,0,1,by norm_num,by simp [hz],?_⟩
  have he : ((0:ℝ):ℂ) • jx N + transverse N 0 1 = jz N := by
    apply ContinuousLinearMap.ext
    intro v
    change ((0:ℝ):ℂ) • jx N v + transverse N 0 1 v = jz N v
    simp [PathQuench.transverse_z]
  rw [he,Mixed.noise,hz,zero_pow (by decide : 2 ≠ 0),sub_zero]
  refine le_trans (b:=chargeCost σ * mean σ (jx N)^2) ?_
    (mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg (mean σ (jy N))])
      (charge_nonneg d))
  rw [chargeCost,div_mul_cancel₀ _ (sq_pos_of_pos hx).ne']

theorem charge_readout (hs : H.toLinearMap.IsSymmetric) (hq : Commute H (jz N))
    (d : Density σ) (hx : 0 < mean σ (jx N)) (hz : mean σ (jz N) = 0) {t : ℝ}
    (ht : loss H (jx N) σ t ≤ mean σ (jx N)/2) :
    mean σ (jx N)/2 ≤ mean (after H σ t) (jx N) ∧
    chargeCost (after H σ t) ≤ 4*chargeCost σ ∧ Witness (after H σ t) (4*chargeCost σ) := by
  have hm : mean σ (jx N)/2 ≤ mean (after H σ t) (jx N) := by
    unfold loss at ht
    linarith only [ht]
  have hp := (half_pos hx).trans_le hm
  have hd := orbit_density d (propagator_unitary hs t)
  have hu : chargeCost (after H σ t) ≤ 4*chargeCost σ := by
    rw [chargeCost,conserved hs (hq.pow_right 2),div_le_iff₀ (sq_pos_of_pos hp),mul_assoc]
    have hc := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hx).le hm 2)
      (charge_nonneg d)
    have he : chargeCost σ * mean σ (jx N)^2 = N*mean σ (jz N^2) :=
      div_mul_cancel₀ _ (sq_pos_of_pos hx).ne'
    linear_combination 4*hc - he
  exact ⟨hm,hu,(charge_witness hd hp ((conserved hs hq σ t).trans hz)).mono hu⟩

theorem Passive.charge (p : Passive (field H (jx N) h) σ δ)
    (hs : H.toLinearMap.IsSymmetric) (hq : Commute H (jz N))
    (hh : 0 < h) (hc : ‖comm (jx N) (comm H (jx N))‖ ≤ C)
    (hx : 0 < mean σ (jx N)) (hz : mean σ (jz N) = 0) {t : ℝ}
    (ht : C*h*t^2/2+Real.sqrt (2*C*δ)*|t| ≤ mean σ (jx N)/2) :
    mean σ (jx N)/2 ≤ mean (after H σ t) (jx N) ∧
    chargeCost (after H σ t) ≤ 4*chargeCost σ ∧ Witness (after H σ t) (4*chargeCost σ) :=
  charge_readout hs hq p.density hx hz
    ((p.survival hs (FieldGround.x_symmetric _) hh hc t).2.trans ht)

theorem zero_charge (hs : H.toLinearMap.IsSymmetric)
    (hr : ∀ v, allX N (H v) = H (allX N v)) (h β : ℝ) :
    mean (base (field H (jx N) h) β) (jz N) = 0 := by
  let R := DiffuseSpin.reflect N
  have hu : R*R = 1 := ContinuousLinearMap.ext FieldGround.allX_twice
  have hc : Commute (field H (jx N) h) R := by
    apply ContinuousLinearMap.ext
    intro v
    change field H (jx N) h (allX N v) = allX N (field H (jx N) h v)
    rw [field,sub_apply,sub_apply,map_sub,smul_apply,smul_apply,map_smul,hr,FieldGround.allX_jx]
  have hm : Commute R (base (field H (jx N) h) β) := by
    rw [base,root_sq (field_symmetric hs (FieldGround.x_symmetric _) h)]
    exact (HybridQuench.commute_scalar (HybridQuench.commute_scalar hc _).exp_left _).symm
  have hz : jz N*R = -(R*jz N) := by
    apply ContinuousLinearMap.ext
    intro v
    change jz N (allX N v) = -allX N (jz N v)
    rw [←PathQuench.transverse_z,allX_transverse,neg_neg]
  rw [mean,GibbsSymmetry.cyclic,MeanField.trace_anti hu hz hm,Complex.zero_re]

theorem gibbs_charge (hs : H.toLinearMap.IsSymmetric) (hq : Commute H (jz N))
    (hr : ∀ v, allX N (H v) = H (allX N v)) (hh : 0 < h) (hβ : 0 ≤ β)
    (hc : ‖comm (jx N) (comm H (jx N))‖ ≤ C) (t : ℝ) :
    let ρ := base (field H (jx N) h) β
    0 < mean ρ (jx N) → C*h*t^2 ≤ mean ρ (jx N) →
      mean ρ (jx N)/2 ≤ mean (after H ρ t) (jx N) ∧
      chargeCost (after H ρ t) ≤ 4*chargeCost ρ ∧ Witness (after H ρ t) (4*chargeCost ρ) := by
  intro ρ hx ht
  apply (gibbs_state (field_symmetric hs (FieldGround.x_symmetric _) h) hβ).charge
    hs hq hh hc hx (zero_charge hs hr h β)
  rw [mul_zero,Real.sqrt_zero,zero_mul,add_zero]
  exact div_le_div_of_nonneg_right ht (by norm_num)

end Squeezing.FieldRelease
