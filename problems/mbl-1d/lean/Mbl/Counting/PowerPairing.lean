module

public import Mbl.LateTime.Frobenius

/-!
# Trace bounds by moving the evolution between two distant cuts

We insert a twist E at one cut and two observables G,F at the other.
Replacing G by a rotated copy of F leaves a term containing the positive matrix FF*.
Moving the evolution onto G,F and the current J leaves an endpoint
error and two terms controlled by changes of G and F in mean square.
All bounds use normalized trace, independently of the matrix size.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.Power

open Matrix Finset MeasureTheory Mbl.Memory
open scoped Matrix.Norms.L2Operator

variable {K : Type*} [Fintype K] {U E F G J : Matrix K K ℂ}

open Mbl.LateTime

/-- The complex trace in the maximally mixed state. -/
def tau (A : Matrix K K ℂ) := trace A / (Fintype.card K : ℂ)

/-- Tracial Cauchy–Schwarz, also for matrices with complex trace. -/
theorem trace_cs (A B : Matrix K K ℂ) :
    ‖tau (A*B)‖ ≤ Real.sqrt (hsSq A) * Real.sqrt (hsSq B) := by
  rw [tau,norm_div,Complex.norm_natCast,hsSq,hsSq,← frobenius_trace,← frobenius_trace,
    Real.sqrt_div (sq_nonneg _),Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (frobenius_nonneg _),Real.sqrt_sq (frobenius_nonneg _),
    div_mul_div_comm,Real.mul_self_sqrt (by positivity)]
  exact div_le_div_of_nonneg_right (trace_frobenius _ _) (by positivity)

lemma tau_sub (A B : Matrix K K ℂ) : tau (A-B) = tau A - tau B := by
  rw [tau,tau,tau,trace_sub,sub_div]

lemma tau_add (A B : Matrix K K ℂ) : tau (A+B) = tau A + tau B := by
  rw [tau,tau,tau,trace_add,add_div]

lemma tau_smul (z : ℂ) (A : Matrix K K ℂ) : tau (z • A) = z * tau A := by
  rw [tau,tau,trace_smul,smul_eq_mul,mul_div_assoc]

lemma tau_cycle (A B : Matrix K K ℂ) : tau (A*B) = tau (B*A) := by
  rw [tau,tau,trace_mul_comm]

private lemma rev (A : Matrix K K ℂ) : hsSq (star A) = hsSq A := by
  rw [hsSq,star_star,trace_mul_comm,hsSq]

private lemma left_pair (D A B : Matrix K K ℂ) (hJ : J.IsHermitian) :
    ‖tau (D*A*star B*J)‖ ≤ Real.sqrt (hsSq A) * Real.sqrt (hsSq (star D*J*B)) := by
  rw [← rev (star D*J*B),star_mul,star_mul,star_star,hJ.isSelfAdjoint.star_eq,
    mul_assoc (D*A),mul_assoc D,tau_cycle D,mul_assoc A]
  simpa only [mul_assoc] using trace_cs A (star B*J*D)

/-- The pairing with the difference of the forward twist and its initial value.
Here U is the forward propagator and G,F are measured at neighboring angles. -/
def phi (U E F G J : Matrix K K ℂ) := tau ((coords (star U) E-E)*G*star F*J)

/-- The remote phase after undoing the angle offset Y. -/
def remote (U E Y : Matrix K K ℂ) := (coords (star U) E-E)*Y

lemma sqrt_hsSq (A : Matrix K K ℂ) :
    Real.sqrt (hsSq A) = frobeniusNorm A / Real.sqrt (Fintype.card K : ℝ) := by
  rw [hsSq,← frobenius_trace,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (frobenius_nonneg _)]

lemma sqrt_hsSq_mul [DecidableEq K] (A B : Matrix K K ℂ) :
    Real.sqrt (hsSq (A*B)) ≤ ‖A‖ * Real.sqrt (hsSq B) := by
  rw [sqrt_hsSq,sqrt_hsSq,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (frobenius_mul_left _ _) (by positivity)

/-- The correction term in the factorization is bounded by a product
of the two mean-square costs. -/
theorem current_cost (F J : Matrix K K ℂ) :
    ‖tau (F*star F*J)‖ ≤ Real.sqrt (hsSq F) * Real.sqrt (hsSq (J*F)) := by
  rw [mul_assoc,tau_cycle F,mul_assoc]
  simpa only [rev] using trace_cs (star F) (J*F)

/-- Replacing G by YF incurs only a mean-square error. The cyclic
permutation moves the extra rotation Y onto the remote phase. -/
theorem replacement (U E Y F G : Matrix K K ℂ) (hJ : J.IsHermitian) :
    ‖phi U E F G J - tau (F*star F*J*remote U E Y)‖ ≤ Real.sqrt (hsSq (G-Y*F)) *
      Real.sqrt (hsSq (star (coords (star U) E-E)*J*F)) := by
  have h : tau (F*star F*J*remote U E Y) = phi U E F (Y*F) J := by
    rw [tau_cycle,remote,phi]
    simp only [mul_assoc]
  rw [h,phi,phi,← tau_sub,← sub_mul,← sub_mul,← mul_sub]
  exact left_pair _ _ _ hJ

variable [DecidableEq K]

/-- The lower comparison, before scalar factorization of the two cuts. -/
theorem lower [Nonempty K] (hu : U ∈ unitary (Matrix K K ℂ))
    (he : E ∈ unitary (Matrix K K ℂ)) (Y F G : Matrix K K ℂ) (hJ : J.IsHermitian) :
    ‖phi U E F G J - tau (F*star F*J*remote U E Y)‖ ≤
      Real.sqrt (hsSq (G-Y*F)) * (2 * Real.sqrt (hsSq (J*F))) := by
  refine (replacement U E Y F G hJ).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  rw [mul_assoc]
  refine (sqrt_hsSq_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  rw [norm_star]
  refine (norm_sub_le _ _).trans ?_
  rw [coords_norm (Unitary.star_mem hu),CStarRing.norm_of_mem_unitary he]
  norm_num

lemma tau_coords (hu : U ∈ unitary (Matrix K K ℂ)) (A : Matrix K K ℂ) :
    tau (coords U A) = tau A := by
  rw [tau,tau,coords_trace hu]

/-- The term left by evolving the test current backward. -/
def boundary (U E F G J : Matrix K K ℂ) :=
    tau (E*coords U G*star (coords U F)*(coords U J-J))

/-- Moving the forward evolution to the other three factors gives an exact
decomposition with one difference in each term. -/
theorem decompose (hu : U ∈ unitary (Matrix K K ℂ)) (E F G J : Matrix K K ℂ) :
    phi U E F G J = boundary U E F G J +
      tau (E*(coords U G-G)*star F*J) +
      tau (E*coords U G*star (coords U F-F)*J) := by
  have hE : coords U (coords (star U) E) = E := by
    simpa only [star_star] using coords_inv (Unitary.star_mem hu) E
  rw [phi,sub_mul,sub_mul,sub_mul,tau_sub,← tau_coords hu (coords (star U) E*G*star F*J),
    coords_mul hu,coords_mul hu,coords_mul hu,hE,coords_star,boundary,
    ← tau_add,← tau_add,← tau_sub,star_sub]
  congr 1
  noncomm_ring

/-- The upper comparison keeps the exact error from the two endpoints.
No commutation of the two cuts is needed. -/
theorem upper (hu : U ∈ unitary (Matrix K K ℂ)) (he : E ∈ unitary (Matrix K K ℂ))
    (F G : Matrix K K ℂ) (hJ : J.IsHermitian) :
    ‖phi U E F G J‖ ≤ ‖boundary U E F G J‖ +
      Real.sqrt (hsSq (coords U G-G)) * Real.sqrt (hsSq (J*F)) +
      Real.sqrt (hsSq (coords U F-F)) * Real.sqrt (hsSq (J*E*coords U G)) := by
  have hG := left_pair E (coords U G-G) F hJ
  rw [mul_assoc (star E),hsSq_unitary_mul (Unitary.star_mem he)] at hG
  have hF : ‖tau (E*coords U G*star (coords U F-F)*J)‖ ≤
      Real.sqrt (hsSq (coords U F-F)) * Real.sqrt (hsSq (J*E*coords U G)) := by
    rw [mul_assoc (E*coords U G),tau_cycle (E*coords U G),mul_assoc (star _),← mul_assoc J]
    simpa only [rev] using trace_cs (star (coords U F-F)) (J*E*coords U G)
  rw [decompose hu]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add le_rfl hG)) hF)

end Mbl.Counting.Power
