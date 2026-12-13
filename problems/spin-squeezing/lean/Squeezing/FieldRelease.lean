module

public import Squeezing.FieldReleaseCalculus
public import Squeezing.DiffuseInterpolation
public import Squeezing.ProductEnergyTorque
public import Squeezing.GraphEnergyMeanPrediction
public import Squeezing.VelocityDynamics

@[expose] public section

/-!
# Survival of a field-selected signal after the field is removed

An initial state is passive up to an energy error if no unitary
can lower its energy by more than that error. Passivity for the
Hamiltonian with a field controls the loss of the selected observable
under subsequent evolution without the field.
-/

noncomputable section
namespace Squeezing.FieldRelease

open ChainOperators Conjecture Mixed MixedNoise GuardHilbert TowerIdentity Ward
  Velocity GraphEnergy GraphEnergy.Thermal
open Filter
open scoped Topology InnerProductSpace

variable {N : ℕ} {H X A B σ U : Op N} {h C δ β : ℝ}


structure Passive (G σ : Op N) (δ : ℝ := 0) : Prop where
  density : Density σ
  nonneg : 0 ≤ δ
  lower : ∀ U ∈ unitary (Op N), mean σ G ≤ mean (evolve U σ) G + δ

def after (H σ : Op N) (t : ℝ) := evolve (propagator H t) σ

def loss (H X σ : Op N) (t : ℝ) := mean σ X - mean (after H σ t) X

def rate (H X σ : Op N) (t : ℝ) := mean (after H σ t) (torque X H)

theorem mean_after (H σ A : Op N) (t : ℝ) :
    mean (after H σ t) A = mean σ (translate H A t) :=
  ProductEnergy.mean_dual H σ A t

theorem conserved (hs : H.toLinearMap.IsSymmetric) (hc : Commute H A)
    (σ : Op N) (t : ℝ) : mean (after H σ t) A = mean σ A := by
  rw [mean_after,translate_unchanged hs hc]

theorem mean_path (hs : H.toLinearMap.IsSymmetric) (σ A : Op N) (t : ℝ) :
    HasDerivAt (fun r => mean (after H σ r) A)
      (mean (after H σ t) (torque H A)) t := by
  simp only [mean_after]
  exact DiffuseSpin.mean_deriv (derivative_at hs A t) σ

theorem loss_zero (H X σ : Op N) : loss H X σ 0 = 0 := by
  rw [loss,mean_after,translate_zero,sub_self]

theorem loss_path (hs : H.toLinearMap.IsSymmetric) (X σ : Op N) (t : ℝ) :
    HasDerivAt (loss H X σ) (rate H X σ t) t := by
  have ht : torque X H = -torque H X := by
    change Complex.I • (X*H-H*X) = -(Complex.I • (H*X-X*H))
    apply ContinuousLinearMap.ext
    intro v
    simp only [smul_apply,neg_apply,sub_apply,smul_sub]
    abel
  have hn (ρ A : Op N) : mean ρ (-A) = -mean ρ A := by
    have he : -A = (((-1:ℝ):ℂ) • A) := by
      apply ContinuousLinearMap.ext
      intro v
      simp only [neg_apply,smul_apply,Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul]
    rw [he,mean_scale,neg_one_mul]
  rw [rate,ht,hn]
  exact (mean_path hs σ X t).const_sub (mean σ X)

theorem curvature (X H : Op N) : torque X (torque X H) = comm X (comm H X) := by
  change Complex.I • (X*(Complex.I • (X*H-H*X))-(Complex.I • (X*H-H*X))*X) =
    X*(H*X-X*H)-(H*X-X*H)*X
  apply ContinuousLinearMap.ext
  intro v
  simp only [smul_apply,mul_apply_eq_comp,map_smul,sub_apply,map_sub,smul_sub,
    smul_smul,←sq,Complex.I_sq,neg_one_smul]
  abel

theorem rotation_bound (hs : H.toLinearMap.IsSymmetric) (hx : X.toLinearMap.IsSymmetric)
    (hd : Density σ) (hc : ‖comm X (comm H X)‖ ≤ C) (t r : ℝ) :
    mean (after X (after H σ t) r) H ≤ mean (after H σ t) H + r*rate H X σ t + C*r^2/2 := by
  have hh (s : ℝ) :
      mean (after X (after H σ t) s) (torque X (torque X H)) ≤ C := by
    rw [curvature,mean_after,mean_after]
    exact (le_abs_self _).trans ((MeanField.mean_norm hd _).trans
      ((translate_norm hs).trans ((translate_norm hx).trans hc)))
  have hu := quadratic (mean_path hx (after H σ t) H)
    (mean_path hx _ (torque X H)) hh r
  rw [mean_after X _ H 0,translate_zero,mean_after X _ (torque X H) 0,translate_zero] at hu
  exact hu

namespace Passive
variable (p : Passive (field H X h) σ δ)
include p

theorem constraint (hs : H.toLinearMap.IsSymmetric) (hx : X.toLinearMap.IsSymmetric)
    (hc : ‖comm X (comm H X)‖ ≤ C) (t r : ℝ) :
    0 ≤ δ + h*loss H X σ t + r*rate H X σ t + C*r^2/2 := by
  have hu := p.lower (propagator X r*propagator H t)
    (Submonoid.mul_mem _ (propagator_unitary hx r) (propagator_unitary hs t))
  rw [evolve_product] at hu
  change mean σ (field H X h) ≤ mean (after X (after H σ t) r) (field H X h) + δ at hu
  rw [field,mean_sub,mean_sub,mean_scale,mean_scale,conserved hx (Commute.refl _)] at hu
  have hw := rotation_bound hs hx p.density hc t r
  rw [conserved hs (Commute.refl _)] at hw
  unfold loss
  linarith only [hu,hw]

theorem survival (hs : H.toLinearMap.IsSymmetric) (hx : X.toLinearMap.IsSymmetric)
    (hh : 0 < h) (hc : ‖comm X (comm H X)‖ ≤ C) (t : ℝ) :
    -δ/h ≤ loss H X σ t ∧ loss H X σ t ≤ C*h*t^2/2+Real.sqrt (2*C*δ)*|t| :=
  path hh ((norm_nonneg _).trans hc) p.nonneg (loss_path hs X σ)
    (loss_zero H X σ) (p.constraint hs hx hc) t

omit p in
theorem exact (q : Passive (field H X h) σ) (hs : H.toLinearMap.IsSymmetric)
    (hx : X.toLinearMap.IsSymmetric) (hh : 0 < h) (hc : ‖comm X (comm H X)‖ ≤ C) (t : ℝ) :
    0 ≤ loss H X σ t ∧ loss H X σ t ≤ C*h*t^2/2 := by
  simpa only [neg_zero,zero_div,mul_zero,Real.sqrt_zero,zero_mul,add_zero] using
    q.survival hs hx hh hc t

end Passive

end Squeezing.FieldRelease
