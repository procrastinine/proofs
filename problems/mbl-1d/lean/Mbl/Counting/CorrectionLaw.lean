module

public import Mbl.Counting.Cut
public import Mbl.Memory.Plateau

/-!
# Transfer of a measured charge at infinite temperature

In the normalized trace state the two marginals agree at every time.
Multiplying each block of the evolution by the difference of its two
charge readings gives precisely the corresponding block of the
commutator. Squaring and summing gives the variance of the transfer.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting

open Finset Matrix Mbl.TraceBasis Mbl.Memory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {K I : Type*} [Fintype K] [DecidableEq K] [Fintype I]
    {P : I → Matrix K K ℂ} {H U : Matrix K K ℂ}

/-- The density matrix for the normalized trace. -/
def tracial (K : Type*) [Fintype K] [DecidableEq K] : Matrix K K ℂ :=
  (Fintype.card K : ℝ)⁻¹ • (1 : Matrix K K ℂ)

lemma tracial_pos : (tracial K).PosSemidef :=
  Matrix.PosSemidef.one.smul (by positivity)

lemma trace_tracial [Nonempty K] : trace (tracial K) = 1 := by
  rw [tracial, trace_smul, trace_one, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_pos.ne')]

lemma mass_tracial (B : Matrix K K ℂ) : mass (tracial K) B = hsSq B := by
  rw [mass_trace, tracial, mul_smul_comm, mul_one, trace_smul, Complex.smul_re,
    smul_eq_mul, hsSq, div_eq_mul_inv, mul_comm]

private lemma tracial_star (B : Matrix K K ℂ) :
    mass (tracial K) (star B) = mass (tracial K) B := by
  rw [mass_tracial, mass_tracial, hsSq, hsSq, star_star, trace_mul_comm]

private lemma sum_mass_tracial (hp : Projective P) (B : Matrix K K ℂ) :
    ∑ i, mass (tracial K) (B * P i) = mass (tracial K) B := by
  have he (i : I) : mass (tracial K) (B * P i) = mass (tracial K) (P i * star B) := by
    rw [← tracial_star (B * P i), star_mul, (hp.positive i).isHermitian.isSelfAdjoint.star_eq]
  simp_rw [he]
  rw [sum_mass hp, tracial_star]

/-- Both marginals of the joint measurement are independent of the evolution. -/
lemma tracial_marginals (hp : Projective P) (hu : U ∈ unitary (Matrix K K ℂ)) (i : I) :
    (∑ j, joint P (tracial K) U i j) = hsSq (P i) ∧
    (∑ j, joint P (tracial K) U j i) = hsSq (P i) := by
  constructor
  · simp_rw [joint, mul_assoc, sum_mass hp, mass_tracial, hsSq_unitary_mul hu]
  · simp_rw [joint, sum_mass_tracial hp, mass_tracial, hsSq_mul_unitary hu]

theorem transfer_mean_zero (hp : Projective P) (hu : U ∈ unitary (Matrix K K ℂ))
    (m : I → ℝ) :
    ∑ i, ∑ j, (m j - m i) * joint P (tracial K) U i j = 0 := by
  simp_rw [sub_mul, sum_sub_distrib]
  rw [sum_comm]
  simp_rw [← Finset.mul_sum, fun i => (tracial_marginals hp hu i).1,
    fun i => (tracial_marginals hp hu i).2, sub_self]

lemma charge_hermitian (hp : Projective P) (m : I → ℝ) : (charge P m).IsHermitian := by
  change star (charge P m) = charge P m
  simp only [charge, star_sum, star_smul, star_trivial,
    fun i => (hp.positive i).isHermitian.isSelfAdjoint.star_eq]

private lemma commutator_block (hp : Projective P) (m : I → ℝ)
    (U : Matrix K K ℂ) (i j : I) :
    joint P (tracial K) (charge P m * U - U * charge P m) i j =
      (m j - m i) ^ 2 * joint P (tracial K) U i j := by
  have he : P j * (charge P m * U - U * charge P m) * P i =
      (m j - m i) • (P j * U * P i) := by
    rw [mul_sub, sub_mul, ← mul_assoc (P j), charge_right hp, smul_mul_assoc, smul_mul_assoc,
      mul_assoc _ (U * _), mul_assoc U, charge_left hp, mul_smul_comm, mul_smul_comm,
      sub_smul, mul_assoc]
  rw [joint, he, mass_smul, joint]

/-- Second moment of the charge transfer in the normalized trace state. -/
def variance (P : I → Matrix K K ℂ) (m : I → ℝ) (H : Matrix K K ℂ) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, (m j - m i) ^ 2 * joint P (tracial K) (propagator H (-t)) i j

theorem variance_eq (hH : H.IsHermitian) (hp : Projective P) (m : I → ℝ) (t : ℝ) :
    variance P m H t = hsSq (orbit H (charge P m) t - charge P m) := by
  have hs : propagator H (-t) = star (propagator H t) := by
    rw [star_propagator hH.isSelfAdjoint, propagator, neg_smul, smul_neg]
  have he (M : Matrix K K ℂ) :
      M * propagator H (-t) - propagator H (-t) * M =
        propagator H (-t) * (orbit H M t - M) := by
    rw [hs, orbit, mixedOrbit, mul_sub, ← mul_assoc, ← mul_assoc,
      (Unitary.mem_iff.mp (propagator_unitary hH.isSelfAdjoint t)).1, one_mul]
  unfold variance
  simp_rw [← commutator_block hp, sum_joint hp, sum_mass_tracial hp, mass_tracial, he,
    hsSq_unitary_mul (propagator_unitary hH.isSelfAdjoint _)]

lemma variance_corr (hH : H.IsHermitian) (hp : Projective P) (m : I → ℝ) (t : ℝ) :
    variance P m H t = 2 * (hsSq (charge P m) - corr H (charge P m) t) := by
  have he := hsSq_sub_smul (orbit H (charge P m) t) (charge P m) 1
  rw [one_smul, hsSq_orbit hH, tracePair,
    (orbit_hermitian H (charge_hermitian hp m) t).isSelfAdjoint.star_eq] at he
  rw [variance_eq hH hp, he, corr]
  ring

end Mbl.Counting
