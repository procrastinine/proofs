module

public import Squeezing.ProductEnergyCollectiveTilt
public import Squeezing.ChargeTorque

@[expose] public section

/-!
# Fourth moments for the physical charge

For noncommuting spin components, domination of the squares alone need
not imply domination of their fourth moments. A double commutator
bounds each mixed anticommutator from below, at a cost of order N²
for an arbitrary initial density.
-/

noncomputable section
namespace Squeezing.ProductEnergy.Collective

open ChainOperators HybridCasimir HybridGibbs Conjecture Mixed MixedNoise Ward
open Velocity GibbsSymmetry GraphCost TowerIdentity GraphEnergy.Thermal
open Complex (I)

theorem anticommutator {R : Type*} [Ring R] [Algebra ℂ R] (X Y Q : R)
    (hx : X*Y-Y*X = I • Q) (hq : Q*X-X*Q = I • Y) :
    X^2*Q^2+Q^2*X^2 =
      X*Q^2*X+X*Q^2*X-((Y^2-Q^2)+(Y^2-Q^2)) := by
  have he := ChargeTorque.first (0:R) X Y Q 1 (Commute.zero_left _) hq
  have hd := ChargeTorque.second X Y Q 1 hx hq
  rw [←he,Complex.ofReal_one,one_smul,zero_add,mul_one,
    Complex.ofReal_ofNat,two_smul] at hd
  conv_rhs => rw [←hd]
  noncomm_ring

variable {N : ℕ} {K ρ X Y Q : Op N} {β J u m A : ℝ}

theorem starX (N : ℕ) : star (jx N) = jx N :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr jx_symmetric

theorem starY (N : ℕ) : star (jy N) = jy N :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (conjugate_symmetric _)

theorem starZ (N : ℕ) : star (jz N) = jz N :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (axial_symmetric _)

theorem starD (N : ℕ) (m : ℝ) : star (deviationX N (2*m)) = deviationX N (2*m) := by
  rw [deviationX,star_sub (jx N) (((N*(2*m)/2:ℝ):ℂ) • (1:Op N)),
    star_smul,star_one,starX,Complex.star_def,Complex.conj_ofReal]

theorem starF (N : ℕ) (m : ℝ) : star (fluctuationOp N m) = fluctuationOp N m := by
  let D := deviationX N (2*m)
  rw [fluctuationOp,star_add (D^2 + jy N^2) (jz N^2),star_add (D^2) (jy N^2),
    star_pow,star_pow,star_pow,starD,starY,starZ]

theorem mean_square_rms (d : Density ρ) (hs : star X = X) :
    mean ρ (X^2) = rms ρ X ^ 2 := by
  rw [rms_eq d.positive,hs,sq]

theorem mixed_lower (d : Density ρ) (hs : star X = X) (ht : star Y = Y)
    (hz : star Q = Q) (hY : ‖Y‖ ≤ N/2)
    (hx : X*Y-Y*X = I • Q) (hq : Q*X-X*Q = I • Y) :
    -(N:ℝ)^2/2 ≤ mean ρ (X^2*Q^2+Q^2*X^2) := by
  have hh : 0 ≤ mean ρ (X*Q^2*X) := by
    have h := mean_star_mul_nonneg d.positive (Q*X)
    rw [star_mul,hs,hz] at h
    simpa only [sq,mul_assoc] using h
  have hu := pow_le_pow_left₀ prepared_nonneg
    ((prepared_le_norm d.positive d.trace).trans hY) 2
  rw [anticommutator X Y Q hx hq,mean_sub,mean_add,mean_add,mean_sub,
    mean_square_rms d ht,mean_square_rms d hz]
  linarith only [hh,hu,sq_nonneg (rms ρ Q)]

theorem x_mixed (d : Density ρ) (m : ℝ) :
    -(N:ℝ)^2/2 ≤ mean ρ (deviationX N (2*m)^2*jz N^2+jz N^2*deviationX N (2*m)^2) := by
  refine mixed_lower d (starD _ _) (starY _) (starZ _)
    (transverse_norm N 1 0 (by norm_num)) ?_ ?_
  · rw [deviationX,sub_mul,mul_sub,scalar_mul,mul_scalar,one_mul,mul_one,
      sub_sub_sub_cancel_right]
    exact (spin_algebra N).1
  rw [deviationX,sub_mul,mul_sub,scalar_mul,mul_scalar,one_mul,mul_one,
    sub_sub_sub_cancel_right]
  exact (spin_algebra N).2.2

theorem y_mixed (d : Density ρ) :
    -(N:ℝ)^2/2 ≤ mean ρ (jy N^2*jz N^2+jz N^2*jy N^2) := by
  refine mixed_lower d (starY _) (Y := -jx N) (by rw [star_neg (jx N),starX])
    (starZ _) (by rw [norm_neg]; exact jx_norm N) ?_ ?_
  · rw [neg_mul (jx N) (jy N),mul_neg (jy N) (jx N),neg_sub_neg]
    exact (spin_algebra N).1
  rw [smul_neg,←neg_sub]
  exact congrArg Neg.neg (show jy N*jz N-jz N*jy N = I • jx N from (spin_algebra N).2.1)

theorem charge_fourth (d : Density ρ) (m : ℝ) :
    rms ρ (jz N^2)^2 ≤ rms ρ (fluctuationOp N m)^2+(N:ℝ)^2 := by
  let D := deviationX N (2*m)
  let P := D^2 + jy N^2
  have hp : star P = P := by
    unfold P D
    rw [star_add (deviationX N (2*m)^2) (jy N^2),star_pow,star_pow,starD,starY]
  have hz : star (jz N^2) = jz N^2 := by rw [star_pow,starZ]
  have he : (fluctuationOp N m)^2 =
      P^2+(jz N^2)^2+(D^2*jz N^2+jz N^2*D^2)+(jy N^2*jz N^2+jz N^2*jy N^2) := by
    change (D^2+jy N^2+jz N^2)^2 = _
    unfold P
    simp only [sq,add_mul,mul_add]
    abel
  rw [←mean_square_rms d (starF _ _),←mean_square_rms d hz,he,mean_add,mean_add,mean_add,
    mean_square_rms d hp]
  unfold D
  linarith only [x_mixed d m,y_mixed d,sq_nonneg (rms ρ P)]

theorem charge_rms (hN : 0 < N) (hk : Rotational K) (h : Peak K β J m A) :
    rms (initial K β J m) (jz N^2) ≤ (radialBound (β*J/2) m A+1)*N := by
  have hr := radialBound_pos h.scale h.radius A
  apply le_of_sq_le_sq _ (by positivity)
  apply (charge_fourth (initial_density hk _ _ _) m).trans
  apply le_trans (add_le_add_left (pow_le_pow_left₀ prepared_nonneg (radial_rms hN hk h) 2) _)
  nlinarith only [mul_nonneg hr.le (sq_nonneg (N:ℝ))]

end Squeezing.ProductEnergy.Collective
