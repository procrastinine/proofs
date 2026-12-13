module

public import Mbl.Jacobi.Heavy

/-!
# The product of all level differences from a given eigenvalue

For a real symmetric matrix plus diagonal disorder, a small derivative of
the characteristic polynomial at any eigenvalue in a specified window has
a power-law probability. The estimate is uniform in the background matrix.
No tridiagonal structure is used in this part of the argument.
-/

@[expose] public section
noncomputable section

open Finset Function Matrix MeasureTheory
open scoped ENNReal

namespace Mbl.Jacobi

open Probability

variable {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}

/-- The full list of eigenvalues, including multiplicities. -/
def levels (hA : A.IsHermitian) (x : I → ℝ) :=
  (hA.add (isHermitian_diagonal x)).eigenvalues

/-- A level in the chosen window has small product of differences from
all other listed levels. A repeated level has product zero. -/
def SmallProduct (hA : A.IsHermitian) (M δ : ℝ) (x : I → ℝ) : Prop :=
  ∃ a, levels hA x a ∈ Set.Icc (-M) M ∧
    |∏ b ∈ univ.erase a, (levels hA x a - levels hA x b)| ≤ δ

lemma SmallProduct.heavy {hA : A.IsHermitian} {x : I → ℝ} {M δ : ℝ}
    (h : SmallProduct hA M δ x) : ∃ i, HeavyLevel A i M δ x := by
  obtain ⟨a, ha, hh⟩ := h
  let hH := hA.add (isHermitian_diagonal x)
  let u := (hH.eigenvectorBasis a).ofLp
  have hu : ∑ j, u j ^ 2 = 1 := by
    have hnorm := EuclideanSpace.norm_sq_eq (hH.eigenvectorBasis a)
    rw [hH.eigenvectorBasis.norm_eq_one] at hnorm
    simpa only [Real.norm_eq_abs, sq_abs, one_pow] using hnorm.symm
  obtain ⟨i, hi, hi'⟩ := mass_bounds hu
  refine ⟨i, levels hA x a, u, ha, ?_, hu, hi, hH.mulVec_eigenvectorBasis a⟩
  rw [deletion, levels, cofactor_eigenvalue hH, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) hi').trans hh

/-- Coefficient accounting for the choice of a site, for the restricted
energy window and for the conditional interval estimates. -/
def productCost (N : ℕ) (M ρ β s : ℝ) :=
  N * (siteCost N ρ β * (1 + 2 * M) * (tailCost ρ β s ^ N * 2 ^ s) ^ β)

variable {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ] {ρ β s M δ : ℝ}

theorem smallProduct_measure (hA : A.IsHermitian)
    (hμ : ∀ i, ConditionalBound μ i (powerLaw ρ β)) (hρ : 0 ≤ ρ)
    (hs : 0 ≤ s) (hsβ : s < β) (hβ : β ≤ 1) (hM : 0 ≤ M) (hδ : 0 < δ) :
    μ {x | SmallProduct hA M δ x} ≤
      powerLaw (productCost (Fintype.card I) M ρ β s) (s * β) δ := by
  have hsub : {x | SmallProduct hA M δ x} ⊆ ⋃ i, {x | HeavyLevel A i M δ x} :=
    fun _ h => Set.mem_iUnion.mpr (SmallProduct.heavy h)
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans
    ((sum_le_sum (s := univ) (fun i _ => heavyLevel_measure hA hμ hρ hs hsβ hβ i hM hδ)).trans_eq ?_))
  have hc := zero_le_one.trans (one_le_tailCost hρ hsβ)
  rw [sum_const, card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), powerLaw, productCost, Real.mul_rpow
      (by norm_num : (0 : ℝ) ≤ 2) hδ.le, ← mul_assoc (tailCost _ _ _ ^ _),
    Real.mul_rpow (by positivity) (by positivity), Real.rpow_mul hδ.le]
  congr 1
  ring

/-- A common exponential base independent of the matrix size. -/
def productBase (M ρ β s : ℝ) := 96 * (1 + ρ) * (1 + 2 * M) * tailCost ρ β s

lemma productCost_le (N : ℕ) (hρ : 0 ≤ ρ) (hs : 0 ≤ s)
    (hsβ : s < β) (hβ : β ≤ 1) (hM : 0 ≤ M) :
    productCost N M ρ β s ≤ productBase M ρ β s ^ N := by
  have hc := one_le_tailCost hρ hsβ
  have hcp := zero_lt_one.trans_le hc
  by_cases hn : N = 0
  · simp [productCost, hn]
  have hn' : 1 ≤ N := by omega
  have hn'' : (1 : ℝ) ≤ N := by exact_mod_cast hn'
  have h1 : (2 * (N : ℝ)) ^ β ≤ 2 * N :=
    Real.rpow_le_self_of_one_le (by linarith) hβ
  have h2 : (tailCost ρ β s ^ N * 2 ^ s) ^ β ≤ tailCost ρ β s ^ N * 2 := by
    refine (Real.rpow_le_self_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc) (Real.one_le_rpow (by norm_num) hs)) hβ).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le (by norm_num)
      (hsβ.le.trans hβ)) (by positivity)
  have h3 : 2 * (N : ℝ) + 1 ≤ 3 * N := by linarith
  have h4 : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast (@Nat.lt_two_pow_self N).le
  unfold productCost siteCost productBase
  calc
    _ ≤ (N : ℝ) * (3 * N * (1 + ρ) * (2 * N) * (1 + 2 * M) *
        (tailCost ρ β s ^ N * 2)) := by gcongr; linarith
    _ = 12 * (N : ℝ) ^ 3 * (1 + ρ) * (1 + 2 * M) * tailCost ρ β s ^ N := by ring
    _ ≤ 12 ^ N * ((2 : ℝ) ^ N) ^ 3 * (1 + ρ) ^ N * (1 + 2 * M) ^ N *
        tailCost ρ β s ^ N := by
      have hpow (a : ℝ) (ha : 1 ≤ a) : a ≤ a ^ N := by
        simpa only [pow_one] using pow_le_pow_right₀ ha hn'
      gcongr
      all_goals exact hpow _ (by linarith)
    _ = _ := by
      rw [pow_right_comm (2 : ℝ) N 3, ← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]
      norm_num

/-- Uniform spacing product estimate on a bounded energy window. -/
theorem smallProduct_exponential (hA : A.IsHermitian)
    (hμ : ∀ i, ConditionalBound μ i (powerLaw ρ β)) (hρ : 0 ≤ ρ)
    (hs : 0 ≤ s) (hsβ : s < β) (hβ : β ≤ 1) (hM : 0 ≤ M) (hδ : 0 < δ) :
    μ {x | SmallProduct hA M δ x} ≤
      powerLaw (productBase M ρ β s ^ Fintype.card I) (s * β) δ :=
  (smallProduct_measure hA hμ hρ hs hsβ hβ hM hδ).trans <|
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (productCost_le _ hρ hs hsβ hβ hM) (Real.rpow_nonneg hδ.le _))

open Filter Topology in
/-- A vanishing product of differences has probability zero in every
fixed bounded energy window. -/
lemma smallProduct_zero (hA : A.IsHermitian)
    (hμ : ∀ i, ConditionalBound μ i (powerLaw ρ β)) (hρ : 0 ≤ ρ)
    (hβ : 0 < β) (hβ' : β ≤ 1) (hM : 0 ≤ M) :
    μ {x | SmallProduct hA M 0 x} = 0 := by
  let C := productCost (Fintype.card I) M ρ β (β / 2)
  have hp : 0 < β / 2 * β := by positivity
  have ht : Tendsto (powerLaw C (β / 2 * β)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (powerLaw C (β / 2 * β)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_rpow_const hp.le))
    simpa [powerLaw, Real.zero_rpow hp.ne'] using hc.continuousWithinAt
      (s := Set.Ioi 0) (x := 0) |>.tendsto
  apply le_zero_iff.mp
  refine ge_of_tendsto ht ((eventually_mem_nhdsWithin).mono fun δ hδ => ?_)
  refine le_trans (measure_mono ?_) (smallProduct_measure hA hμ hρ
    (by positivity : 0 ≤ β / 2) (by linarith) hβ' hM hδ)
  rintro x ⟨a, ha, he⟩
  exact ⟨a, ha, he.trans (le_of_lt hδ)⟩

/-- Arbitrary real symmetric matrices with diagonal disorder under uniform
conditional Hölder bounds have simple spectrum almost surely. The fields
need not have bounded support. -/
theorem ae_simple (hA : A.IsHermitian) (hμ : ∀ i, ConditionalBound μ i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hβ : 0 < β) (hβ' : β ≤ 1) :
    ∀ᵐ x ∂μ, Function.Injective (levels hA x) := by
  have h (m : ℕ) : ∀ᵐ x ∂μ, ¬ SmallProduct hA m 0 x := by
    rw [ae_iff]
    simpa only [not_not] using smallProduct_zero hA hμ hρ hβ hβ' (Nat.cast_nonneg m)
  filter_upwards [ae_all_iff.mpr h] with x hx
  intro i j hij
  by_contra hne
  obtain ⟨m, hm⟩ := exists_nat_gt |levels hA x i|
  apply hx m
  refine ⟨i, abs_le.mp hm.le, ?_⟩
  have hz : (∏ b ∈ univ.erase i, (levels hA x i - levels hA x b)) = 0 :=
    prod_eq_zero (mem_erase.mpr ⟨Ne.symm hne, mem_univ j⟩) (sub_eq_zero.mpr hij)
  rw [hz, abs_zero]

end Mbl.Jacobi
