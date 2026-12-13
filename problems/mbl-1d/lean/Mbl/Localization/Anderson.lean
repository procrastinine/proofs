module

public import Mbl.Localization.Rates

/-!
# Anderson localization for a finite chain with dependent fields

All bounds below apply to every orthonormal eigenbasis simultaneously.
For any fixed sufficiently small hopping strength they are uniform in
the volume. Random potentials need only a common Hölder concentration
bound conditional on all the other sites.

-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Finset Matrix MeasureTheory
open scoped ENNReal

open Mbl.Probability

variable {I : Type*} [DecidableEq I] [Fintype I] {p : I → ℤ} {i j : I}
    {A H : Matrix I I ℝ} {x : I → ℝ} {M t ρ β s : ℝ}

/-- A spectral estimate at one pair. The denominator for a mode may be
supplied by either the first or the second region. -/
theorem pair_overlap (hp : Function.Injective p) (ha : PathMatrix p A)
    (ht : 0 < t) (ht' : t ≤ 1) (h : Hopping A (t ^ 2)) (hm : DiagonalBound A x M)
    (hn : ¬ ∃ z, |principal A (window (distance p i) (radius p i j)) x z| <
                  t ^ (radius p i j + 1) ∧
                |principal A (window (distance p j) (radius p i j)) x z| <
                  t ^ (radius p i j + 1))
    (U : Modes (A + diagonal x)) :
    U.overlap i j ≤ 4 * decayRate M t ^ (radius p i j + 1) := by
  let r := radius p i j
  have hM : 0 ≤ M := (abs_nonneg _).trans (hm i)
  have hb := pair_transfer h (ha.oneStep i) (ha.oneStep j) (by positivity)
    (pow_le_one₀ ht.le ht') hm (distance_self p i) (distance_self p j) hn U
  apply le_of_mul_le_mul_left _ (pow_pos ht (r + 1))
  exact hb.trans ((add_le_add
    (transfer_geometric hM ht (window_card hp i r) (shell_card hp i r))
    (transfer_geometric hM ht (window_card hp j r) (shell_card hp j r))).trans_eq (by ring))

/-- Simultaneous localization of all modes tested from a specified site. -/
def LocalizedAt (p : I → ℤ) (i : I) (U : Modes H) (d : ℝ) : Prop :=
  ∀ j, i ≠ j → U.overlap i j ≤ 4 * d ^ (radius p i j + 1)

/-- Sum of off-site eigenfunction correlators. -/
def Modes.leakage (U : Modes H) (i : I) := ∑ j ∈ Finset.univ.erase i, U.overlap i j

theorem Modes.leakage_nonneg (U : Modes H) (i : I) : 0 ≤ U.leakage i :=
  Finset.sum_nonneg fun j _ => U.overlap_nonneg i j

theorem LocalizedAt.leakage_bound {U : Modes H} {d : ℝ}
    (h : LocalizedAt p i U d) (hp : Function.Injective p) (hd : 0 ≤ d) (hd' : d < 1) :
    U.leakage i ≤ 16 * d / (1 - d) := by
  unfold Modes.leakage
  refine (Finset.sum_le_sum fun j hj => h j (Finset.mem_erase.mp hj).1.symm).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_radius_le hp i hd hd') (by norm_num : (0 : ℝ) ≤ 4)).trans_eq
    (by ring)

variable {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ]

/-- Exponential decay with distance at one pair, with no chain-length
prefactor. The estimate is uniform over all eigenbases, including
arbitrary orthonormal choices at multiple eigenvalues. -/
theorem pair_failure (hμ : ∀ k, ConditionalBound μ k (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hsβ : s < β)
    (hp : Function.Injective p) (ha : PathMatrix p A) (hij : i ≠ j)
    (ht : 0 < t) (ht' : t ≤ 1) (h : Hopping A (t ^ 2)) (M : ℝ) :
    μ {x | DiagonalBound A x M ∧ ∃ U : Modes (A + diagonal x),
      4 * decayRate M t ^ (radius p i j + 1) < U.overlap i j} ≤
      ENNReal.ofReal (failureRate ρ β s t ^ (radius p i j + 1)) := by
  let r := radius p i j
  refine (measure_mono ?_).trans ((pair_resonance hμ hρ hs hsβ (pow_pos ht (r + 1))
    (pair_disjoint hp hij) A A).trans
    (pair_price hρ hsβ ht (window_card hp i r) (window_card hp j r)))
  rintro x ⟨hm, U, he⟩
  by_contra hn
  exact he.not_ge (pair_overlap hp ha ht ht' h hm hn U)

/-- At one center, every mode is controlled simultaneously in every
direction outside an exceptional set of size independent of the chain. -/
theorem site_failure (hμ : ∀ k, ConditionalBound μ k (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hsβ : s < β)
    (hp : Function.Injective p) (ha : PathMatrix p A)
    (ht : 0 < t) (ht' : t ≤ 1) (h : Hopping A (t ^ 2))
    (hb : failureRate ρ β s t < 1) (M : ℝ) (i : I) :
    let b := failureRate ρ β s t
    μ {x | DiagonalBound A x M ∧ ∃ U : Modes (A + diagonal x),
      ¬ LocalizedAt p i U (decayRate M t)} ≤ ENNReal.ofReal (4 * b / (1 - b)) := by
  let b := failureRate ρ β s t
  let E := fun j => {x | DiagonalBound A x M ∧ ∃ U : Modes (A + diagonal x),
      4 * decayRate M t ^ (radius p i j + 1) < U.overlap i j}
  have h0 : 0 ≤ b := failureRate_nonneg _ _ _ ht.le
  refine (measure_mono ?_).trans ((measure_biUnion_finset_le (Finset.univ.erase i) E).trans ?_)
  · rintro x ⟨hm, U, he⟩
    unfold LocalizedAt at he
    push Not at he
    obtain ⟨j, hj, hbad⟩ := he
    exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr
      ⟨Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ _⟩, hm, U, hbad⟩⟩
  · refine (Finset.sum_le_sum fun j hj => pair_failure hμ hρ hs hsβ hp ha
      (Finset.mem_erase.mp hj).1.symm ht ht' h M).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => pow_nonneg h0 _)]
    exact ENNReal.ofReal_le_ofReal (sum_radius_le hp _ h0 hb)

/-- The customary bounded-disorder form. The diagonal bound is required
only almost surely, with no further regularity of the joint law. -/
theorem anderson (hμ : ∀ k, ConditionalBound μ k (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hsβ : s < β)
    (hp : Function.Injective p) (ha : PathMatrix p A)
    (ht : 0 < t) (ht' : t ≤ 1) (h : Hopping A (t ^ 2))
    (hb : failureRate ρ β s t < 1) (hm : ∀ᵐ x ∂μ, DiagonalBound A x M) (i : I) :
    let b := failureRate ρ β s t
    μ {x | ∃ U : Modes (A + diagonal x), ¬ LocalizedAt p i U (decayRate M t)} ≤
      ENNReal.ofReal (4 * b / (1 - b)) := by
  refine (measure_mono_ae ?_).trans (site_failure hμ hρ hs hsβ hp ha ht ht' h hb M i)
  exact hm.mono fun _ hx hbad => ⟨hx, hbad⟩

end Mbl.Localization
