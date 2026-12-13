module

public import Mbl.LateTime.VectorDephasing
public import Mbl.LateTime.Fluctuation

/-!
# Components of an evolving observable

An operator with zero diagonal in energy coordinates has a Fourier
expansion over ordered pairs of distinct levels. On a unit input
vector the sum of the squared lengths of all components is bounded
by the square of the operator norm.
-/

@[expose] public section
noncomputable section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace Mbl.LateTime

open Memory Probability Probability.Packet

abbrev Transition (ι : Type*) := {p : ι × ι // p.1 ≠ p.2}

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y U H : Matrix ι ι ℂ} {x : ι → ℂ} {E : ι → ℝ} {δ T : ℝ}

lemma transition_sum {V : Type*} [AddCommMonoid V] (f : ι → ι → V)
    (hz : ∀ i, f i i = 0) : (∑ a : Transition ι, f a.val.1 a.val.2) = ∑ i, ∑ j, f i j := by
  let K := univ.filter (fun p : ι × ι => p.1 ≠ p.2)
  let g := fun p : ι × ι => f p.1 p.2
  have he : ∑ a ∈ K, g a = ∑ a : Transition ι, g a.val :=
    sum_subtype K (fun _ => by simp [K]) g
  rw [← show (∑ a ∈ K, g a) = ∑ a : Transition ι, f a.val.1 a.val.2 from he,
    sum_subset (subset_univ K) (f := g) (by
      intro p _ hp
      simp only [K, mem_filter, mem_univ, true_and, ne_eq, not_not] at hp
      unfold g
      rw [hp, hz]), Fintype.sum_prod_type]

omit [Fintype ι] in
def transitionVector (X : Matrix ι ι ℂ) (x : ι → ℂ) (a : Transition ι) : ι → ℂ :=
  Pi.single a.val.1 (X a.val.1 a.val.2 * x a.val.2)

lemma transition_energy (X : Matrix ι ι ℂ) (hx : ∀ i, X i i = 0) (x : ι → ℂ) :
    ∑ a : Transition ι, size (transitionVector X x a)^2 ≤ ‖X‖^2 * size x ^ 2 := by
  have hsize (i j : ι) :
      size (Pi.single i (X i j * x j)) ^ 2 = ‖X i j‖ ^ 2 * ‖x j‖ ^ 2 := by
    simp [size_sq, Pi.single_apply, apply_ite norm, ite_pow, mul_pow]
  simp_rw [transitionVector, hsize]
  rw [transition_sum (fun i j => ‖X i j‖ ^ 2 * ‖x j‖ ^ 2) (fun i => by simp [hx]),
    sum_comm, size_sq, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_mul]
  have hh := pow_le_pow_left₀ (size_nonneg _) (col_bound X j) 2
  rw [size_sq] at hh
  exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)

lemma transition_components (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (hx : ∀ i, coords U X i i = 0) (x : ι → ℂ) (t : ℝ) :
    coords U (orbit H X t) *ᵥ x = ∑ a : Transition ι,
      phase (E a.val.1 - E a.val.2) t • transitionVector (coords U X) x a := by
  rw [show (∑ a : Transition ι,
      phase (E a.val.1 - E a.val.2) t • transitionVector (coords U X) x a) =
      ∑ i, ∑ j, phase (E i - E j) t • Pi.single i (coords U X i j * x j) from
    transition_sum (fun i j => phase (E i - E j) t • Pi.single i (coords U X i j * x j))
      (fun i => by simp [hx])]
  funext i
  simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
    smul_eq_mul, mul_ite, mul_zero, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ,
    ite_true, coords_orbit_apply hU hE, phase, mul_assoc]

lemma transition_moment (hy : ∀ i, Y i i = 0) (X : Matrix ι ι ℂ) (x : ι → ℂ)
    (a : Transition ι) :
    elem (transitionVector X x a) Y (transitionVector X x a) = 0 := by
  rw [transitionVector, elem, Pi.star_single, single_dotProduct, mulVec_single,
    Pi.smul_apply, Matrix.col_apply, hy, smul_zero, mul_zero]

theorem transition_average (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (hδ : 0 < δ) (hT : 0 < T) (hpair : PairGap E δ)
    (ha : ‖X‖ ≤ 1) (hb : ‖Y‖ ≤ 1)
    (hx : ∀ i, coords U X i i = 0) (hy : ∀ i, coords U Y i i = 0)
    (hu : size x = 1) :
    ‖mean (fun t => elem (coords U (orbit H X t) *ᵥ x) (coords U Y)
      (coords U (orbit H X t) *ᵥ x)) T‖ ≤ 18 / (T*δ) := by
  have hn (t : ℝ) : size (coords U (orbit H X t) *ᵥ x) ≤ 1 := by
    apply (size_mulVec _ _).trans
    rw [hu, mul_one, coords_norm hU, orbit_norm (hermitian_of_levels hU hE).isSelfAdjoint]
    exact ha
  have hv : (∑ a : Transition ι, size (transitionVector (coords U X) x a)^2) ≤ 1 := by
    apply (transition_energy _ hx x).trans
    rw [coords_norm hU, hu, one_pow, mul_one]
    exact pow_le_one₀ (norm_nonneg _) ha
  have hh := vector_dephasing hδ hT
    (e := fun a : Transition ι => E a.val.1 - E a.val.2)
    (fun a b h => hpair.difference_separation _ _ _ _ a.property
      (fun he => h (Subtype.ext he))) (transition_components hU hE hx x) hn hv
    (show ‖coords U Y‖ ≤ 1 from (coords_norm hU _).trans_le hb)
  simpa only [transition_moment hy, sum_const_zero, sub_zero] using! hh

end Mbl.LateTime
