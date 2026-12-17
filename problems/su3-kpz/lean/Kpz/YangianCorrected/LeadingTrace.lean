import Kpz.YangianCorrected.PreservedSpin

/-!
# Trace cancellation for three simultaneous exchanges

A doubled physical registration may have many sectors. The trace test below
can use any weight commuting with the two factors that are cycled.
-/

noncomputable section
open Matrix Finset PowerSeries Kpz.Yangian
open scoped ComplexOrder
namespace Kpz.Yangian.Corrected.Fundamental.Braid

attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι : Type} [Fintype ι] [DecidableEq ι]


variable {W : Mat ι} {P Q R : PowerSeries (Mat ι)}

theorem cycle (h : Commute (C W) P) (Q : PowerSeries (Mat ι)) (n : ℕ) :
    trace (W * coeff n (P * Q)) = trace (W * coeff n (Q * P)) := by
  rw [coeff_mul,coeff_mul,Finset.mul_sum,Finset.mul_sum,trace_sum,trace_sum,
    ← Nat.sum_antidiagonal_swap (f := fun p => trace (W * (coeff p.1 Q * coeff p.2 P)))]
  refine Finset.sum_congr rfl fun p _ => ?_
  have he := congrArg (coeff p.1) h.eq
  rw [coeff_C_mul,coeff_mul_C] at he
  change trace (W * (coeff p.1 P * coeff p.2 Q)) =
    trace (W * (coeff p.2 Q * coeff p.1 P))
  rw [← mul_assoc, he, mul_assoc, trace_mul_comm (coeff p.1 P), mul_assoc]

theorem initial_mul {A : Type} [Ring A] {P Q : PowerSeries A} {n : ℕ}
    (h : ∀ i < n, coeff i P = 0) (hq : coeff 0 Q = 1) :
    coeff n (P * Q) = coeff n P := by
  rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ]
  simp only [Nat.sub_self,hq,mul_one]
  rw [Finset.sum_eq_zero, zero_add]
  exact fun i hi => by rw [h i (mem_range.mp hi),zero_mul]

theorem trace_difference (hp : coeff 0 P = 1)
    (hP : Commute (C W) P) (hR : Commute (C W) R)
    {n : ℕ} (h : ∀ i < n, coeff i (P*Q*R - R*Q*P) = 0) :
    trace (W * coeff n (P*Q*R - R*Q*P)) = 0 := by
  rw [coeff_zero_eq_constantCoeff] at hp
  obtain ⟨U,hu⟩ := isUnit_iff_constantCoeff.mpr (hp.symm ▸ isUnit_one : IsUnit (constantCoeff P))
  have hu₀ : coeff 0 U.inv = 1 := by
    have he := congrArg (constantCoeff (R := Mat ι)) U.inv_val
    rw [map_mul,hu,hp,mul_one,map_one] at he
    rw [coeff_zero_eq_constantCoeff]
    exact he
  rw [← initial_mul h hu₀,sub_mul,mul_assoc (R*Q),← hu,U.val_inv,mul_one,
    mul_assoc (↑U) Q, mul_assoc (↑U) (Q*R),map_sub,mul_sub,trace_sub]
  have he : Commute (C W) (↑U : PowerSeries (Mat ι)) := hu.symm ▸ hP
  rw [cycle he _ n, mul_assoc (Q*R), U.inv_val, mul_one,cycle hR Q n,sub_self]

omit [DecidableEq ι] in
theorem ad_null {A B : Mat ι} (h : Commute (A*B-B*A)ᴴ A) :
    A*B-B*A = 0 := by
  have he := h.eq
  rw [← trace_conjTranspose_mul_self_eq_zero_iff, mul_sub,trace_sub,← mul_assoc,he,
    mul_assoc,trace_mul_comm A, mul_assoc, sub_self]


end Kpz.Yangian.Corrected.Fundamental.Braid
