module

public import Mbl.Counting.PowerSeparation

/-!
# Stability of the second moment of the current

Under conjugation the extensive current can change by a sum of end
terms. Against a central observable, the square has the same stability
even though its expansion contains products of end and bulk operators.
We estimate this effect by the errors of the two local approximations.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.Power

open Matrix Finset MeasureTheory Mbl.Memory
open scoped Matrix.Norms.L2Operator

open Mbl.Memory.Ising Mbl.Memory.ProductSystem

section Algebra

variable {K : Type*} [Fintype K] [DecidableEq K] {U : Matrix K K ℂ}

private lemma covariance [Nonempty K] (G A : Matrix K K ℂ) :
    ‖tau (G*A) - tau G * tau A‖ ≤ 2 * (‖G‖ * ‖A‖) := by
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (norm_pair _ _)
    ((norm_mul_le _ _).trans (mul_le_mul (norm_tau _) (norm_tau _)
      (norm_nonneg _) (norm_nonneg _))))

private lemma covariance_bound [Nonempty K] (G G₀ A A₀ : Matrix K K ℂ)
    (he : tau (G₀*A₀) = tau G₀ * tau A₀) :
    ‖tau (G*A) - tau G * tau A‖ ≤
      2 * (‖G-G₀‖ * ‖A‖ + ‖G₀‖ * ‖A-A₀‖) := by
  have hx : tau (G*A) - tau G * tau A =
      (tau ((G-G₀)*A) - tau (G-G₀) * tau A) +
      (tau (G₀*(A-A₀)) - tau G₀ * tau (A-A₀)) := by
    simp only [sub_mul,mul_sub,tau_sub,he]
    ring
  rw [hx,mul_add]
  exact (norm_add_le _ _).trans (add_le_add (covariance _ _) (covariance _ _))

private lemma square_change (W W₀ : Matrix K K ℂ) :
    ‖W^2 - W₀^2‖ ≤ (‖W‖+‖W₀‖)*‖W-W₀‖ := by
  rw [show W^2-W₀^2 = W*(W-W₀)+(W-W₀)*W₀ by noncomm_ring,add_mul,mul_comm ‖W₀‖]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

/-- The two linear terms in the current change involve precisely the
same splitting error as the remote test, now in both cyclic orders. -/
theorem square_decomposition (hu : U ∈ unitary (Matrix K K ℂ))
    (J G W : Matrix K K ℂ) (hw : W = coords U J-J) :
    ‖tau (G*(coords U (J^2)-J^2))‖ ≤
      splitError G J W + splitError W J G + ‖tau (G*W^2) - tau G * tau (W^2)‖ := by
  have he : coords U (J^2)-J^2 = J*W + W*J + W^2 := by
    rw [hw,pow_two J,coords_mul hu]
    noncomm_ring
  have ht : tau W = 0 := by rw [hw,tau_sub,tau_coords hu,sub_self]
  have hf : tau (J*W) + tau (W*J) + tau (W^2) = 0 := by
    rw [← tau_add,← tau_add,← he,tau_sub,tau_coords hu,sub_self]
  have hs : tau (G*(coords U (J^2)-J^2)) =
      (tau (G*J*W) - tau G * tau (J*W) - tau (G*J) * tau W) +
      (tau (W*J*G) - tau W * tau (J*G) - tau (W*J) * tau G) +
      (tau (G*W^2) - tau G * tau (W^2)) := by
    rw [he,mul_add,mul_add,tau_add,tau_add,← mul_assoc G J W,
      tau_cycle (W*J) G,ht]
    linear_combination tau G * hf
  rw [hs,splitError,splitError]
  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

/-- Mean-square change of the weighted current equals the signed
second-moment correction in the unrotated positive matrix FF*. -/
theorem square_identity (hu : U ∈ unitary (Matrix K K ℂ))
    {J : Matrix K K ℂ} (hJ : J.IsHermitian) (F : Matrix K K ℂ) :
    (↑(hsSq (J*coords (star U) F) - hsSq (J*F)) : ℂ) =
      tau (F*star F*(coords U (J^2)-J^2)) := by
  have pair (X : Matrix K K ℂ) : (hsSq (J*X) : ℂ) = tau (X*star X*J^2) := by
    rw [← density_trace,star_mul,hJ.isSelfAdjoint.star_eq,pow_two,
      mul_assoc J X,tau_cycle J]
    simp only [mul_assoc]
  have hi : coords U (coords (star U) F) = F := by
    simpa only [star_star] using coords_inv (Unitary.star_mem hu) F
  rw [Complex.ofReal_sub,pair,pair,← tau_coords hu
    (coords (star U) F*star (coords (star U) F)*J^2),
    coords_mul hu,coords_mul hu,coords_star,hi,mul_sub,tau_sub]

end Algebra

section Product

variable {I : Type*} {σ : I → Type*} [DecidableEq I] [Fintype I]
    [∀ i, DecidableEq (σ i)] [∀ i, Fintype (σ i)] [Nonempty (Config σ)]
    {S T : Finset I} {G₀ W₀ J U : Op σ}

/-- Explicit error for local approximations G₀ and W₀ to the test
observable G and the change W in the current. -/
def squareCost (J G G₀ W W₀ : Op σ) :=
    3 * ‖J‖ * (‖G-G₀‖ * ‖W‖ + ‖G₀‖ * ‖W-W₀‖) +
    3 * ‖J‖ * (‖W-W₀‖ * ‖G‖ + ‖W₀‖ * ‖G-G₀‖) +
    2 * (‖G-G₀‖ * ‖W^2‖ + ‖G₀‖ * ((‖W‖+‖W₀‖)*‖W-W₀‖))

/-- Approximation by separated regions controls the second-moment
change. Each current density must miss at least one of those regions. -/
theorem square_approx {ι : Type*} (s : Finset ι)
    {j : ι → Op σ} {R : ι → Finset I}
    (hu : U ∈ unitary (Op σ)) (G : Op σ)
    (hJ : J = ∑ i ∈ s, j i) (ht : tau J = 0)
    (hg : OnSites S G₀) (hw : OnSites T W₀) (hst : Disjoint S T)
    (hj : ∀ i ∈ s, OnSites (R i) (j i))
    (hm : ∀ i ∈ s, Disjoint S (R i) ∨ Disjoint (R i) T) :
    ‖tau (G*(coords U (J^2)-J^2))‖ ≤ squareCost J G G₀ (coords U J-J) W₀ := by
  refine (square_decomposition hu J G _ rfl).trans
    (add_le_add (add_le_add (split_approx G G₀ J _ W₀ ?_) (split_approx _ W₀ J G G₀ ?_)) ?_)
  · subst J
    exact split_exact s hg hw hst hj hm ht
  · subst J
    refine split_exact s hw hg hst.symm hj ?_ ht
    exact fun i hi => (hm i hi).symm.imp (fun h => h.symm) (fun h => h.symm)
  · have hsq : OnSites T (W₀^2) := by rw [pow_two]; exact hw.mul hw
    exact (covariance_bound _ _ _ _ (factor hg hsq hst)).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (square_change _ _) (norm_nonneg _))) (by norm_num))

end Product

section Doubling

variable {K : Type*} [Fintype K] [DecidableEq K] {U J : Matrix K K ℂ}

/-- The averaging step on two consecutive time windows. -/
def doubled (U F : Matrix K K ℂ) :=
    (1/2:ℂ) • (F + coords (star U) F)

private lemma half (A B : Matrix K K ℂ) :
    hsSq ((1/2:ℂ) • (A+B)) ≤ (hsSq A + hsSq B)/2 := by
  have hh := congrArg (fun x : ℝ => x^2) (smul_cost (1/2:ℂ) (A+B))
  rw [Real.sq_sqrt (hsSq_nonneg _),mul_pow,Real.sq_sqrt (hsSq_nonneg _),
    norm_div,norm_one,show ‖(2:ℂ)‖ = 2 by norm_num] at hh
  linarith only [hh,hsSq_nonneg (A-B),hsSq_parallelogram A B]

/-- The angular derivative evolves under this same contraction. -/
theorem doubled_cost (hu : U ∈ unitary (Matrix K K ℂ)) (F : Matrix K K ℂ) :
    hsSq (doubled U F) ≤ hsSq F := by
  refine (half _ _).trans_eq ?_
  rw [coords_hsSq (Unitary.star_mem hu),add_self_div_two]

/-- Weighted current cost at double time, with the sole correction
given by the second moment of the current. -/
theorem doubled_current (hu : U ∈ unitary (Matrix K K ℂ))
    (hJ : J.IsHermitian) (F : Matrix K K ℂ) :
    hsSq (J*doubled U F) ≤ hsSq (J*F) +
      ‖tau (F*star F*(coords U (J^2)-J^2))‖/2 := by
  rw [doubled,mul_smul_comm,mul_add]
  refine (half _ _).trans ?_
  rw [← square_identity hu hJ F,Complex.norm_real,Real.norm_eq_abs]
  linarith only [le_abs_self (hsSq (J*coords (star U) F) - hsSq (J*F))]

end Doubling

end Mbl.Counting.Power
