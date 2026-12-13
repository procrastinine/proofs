module

public import Squeezing.GraphEnergyGaussianSeedState
public import Squeezing.GraphEnergyGaussianSeedReverse

@[expose] public section

/-!
# How much orientation survives passage through the Gibbs square root?

A meter estimates a charged operator acting on its input. Moving this
estimate from a purifying copy to the physical spin costs a commutator
with the square root of the Gibbs state. Both errors are measured before
averaging over the recorded outcomes, so feedback can align the spin
without any postselection.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer.Seed
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

variable {N : ℕ} {A R Q : Op N}


variable {ι : Type*} [Fintype ι] {K : ι → Op N} {z : ι → ℂ} {L r : ℝ}

theorem complete_hs (hk : ∑ i, star (K i) * K i = 1) (D : Op N) :
    ∑ i, hs (K i * D)^2 = hs D^2 := by
  simp only [hs_sq,star_mul,←Complex.re_sum,←trace_sum]
  have he (i : ι) : star D * star (K i) * (K i * D) =
      star D * (star (K i) * K i) * D := by simp only [mul_assoc]
  simp only [he,←Finset.sum_mul,←Finset.mul_sum,hk,mul_one]

theorem meter_hs (hR : hs R = 1)
    (he : ∀ v : Space N, ∑ i, ‖K i (A v) - z i • K i v‖^2 ≤ L*‖v‖^2) :
    ∑ i, hs (K i * (A - z i • (1:Op N)) * R)^2 ≤ L := by
  let b := EuclideanSpace.basisFun (Exchange.Config N) ℂ
  have h : L * ∑ j, ‖R (b j)‖^2 = L := by rw [←hs_basis b,hR,one_pow,mul_one]
  refine le_trans ?_ h.le
  simp only [hs_basis b,mul_apply_eq_comp,sub_apply,smul_apply,one_apply_eq_self,
    map_sub,map_smul]
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => he _

theorem comm_star_hs (hR : star R = R) (A : Op N) :
    hs (comm R (star A)) = hs (comm A R) := by
  conv_rhs => rw [←hs_star]
  rw [comm_eq,comm_eq,star_minus,star_mul,star_mul,hR]

theorem pass (hR : star R = R) (hn : hs R = 1) (hk : ∑ i, star (K i)*K i = 1)
    (he : ∀ v : Space N, ∑ i, ‖K i (star A v) - star (z i) • K i v‖^2 ≤ L*‖v‖^2) :
    ∑ i, hs ((A - z i • (1:Op N)) * (R * star (K i)))^2 ≤
      2 * (L + hs (comm A R)^2) := by
  have hh (i : ι) : star ((A - z i • (1:Op N)) * (R * star (K i))) =
      K i * (star A - star (z i) • (1:Op N)) * R + K i * comm R (star A) := by
    rw [star_mul,star_mul,star_minus,star_const,star_one,star_star,hR,comm_eq]
    simp only [mul_sub,sub_mul,mul_scalar,scalar_mul,mul_one,mul_assoc]
    abel
  have hi (i : ι) : hs ((A - z i • (1:Op N)) * (R * star (K i)))^2 ≤
      2*(hs (K i * (star A - star (z i) • (1:Op N)) * R)^2 +
        hs (K i * comm R (star A))^2) := by
    rw [←hs_star,hh]
    refine (pow_le_pow_left₀ hs_nonneg hs_add 2).trans ?_
    nlinarith only [sq_nonneg (hs (K i * (star A - star (z i) • (1:Op N)) * R) -
      hs (K i * comm R (star A)))]
  refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
  rw [←Finset.mul_sum,Finset.sum_add_distrib,complete_hs hk,comm_star_hs hR]
  exact mul_le_mul_of_nonneg_left (add_le_add_left (meter_hs hn he) _) (by norm_num)

theorem oriented_error (hq : Q.toLinearMap.IsSymmetric) (ha : Charged Q A r)
    (hR : star R = R) (hn : hs R = 1) (hk : ∑ i, star (K i)*K i = 1)
    {y : ι → ℂ} (hg : ∀ i, gain r (z i) * y i = (‖z i‖:ℂ))
    (he : ∀ v : Space N, ∑ i, ‖K i (star A v) - star (y i) • K i v‖^2 ≤ L*‖v‖^2)
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℂ (Space N)) :
    ∑ i, ∑ j, ‖A (branch R Q K z i (b j)) - (‖z i‖:ℂ) • branch R Q K z i (b j)‖^2 ≤
      2 * (L + hs (comm A R)^2) := by
  have hv (i : ι) (v : Space N) :
      ‖A (branch R Q K z i v) - (‖z i‖:ℂ) • branch R Q K z i v‖ =
      ‖((A - y i • (1:Op N)) * (R * star (K i))) v‖ := by
    rw [branch,mul_apply_eq_comp,rotate_error hq ha (hg i)]
    simp only [mul_apply_eq_comp,sub_apply,smul_apply,one_apply_eq_self]
  simp only [hv,←hs_basis b]
  exact pass hR hn hk he


end Squeezing.Velocity.Pointer.Seed
