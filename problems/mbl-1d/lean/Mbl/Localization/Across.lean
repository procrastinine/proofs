module

public import Mbl.Localization.Ends
public import Mbl.Localization.Anderson

/-!
# Random correlations across a cut

A geometric sum over all pairs of sites across two separated regions
has a bound independent of the number of sites on either side. Applied
to the random eigenfunction correlator, this gives a single event on
which all eigenbases satisfy the required decay across the cut.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Finset Matrix MeasureTheory
open scoped ENNReal

open Mbl.Probability

namespace Bridge

variable {I : Type*} {p : I → ℤ} {L R : Finset I} {a b : ℤ} {q : ℝ}

/-- Contact regions on opposite sides of a middle interval. -/
structure Gap (p : I → ℤ) (L R : Finset I) (a b : ℤ) : Prop where
  left : ∀ i ∈ L, p i ≤ a
  right : ∀ j ∈ R, b ≤ p j
  sep : a < b

theorem Gap.dist (h : Gap p L R a b) {i j : I} (hi : i ∈ L) (hj : j ∈ R) :
    distance p i j = (b - a).toNat + (a - p i).toNat + (p j - b).toNat := by
  have := h.left i hi
  have := h.right j hj
  have := h.sep
  unfold distance
  omega

theorem Gap.ne (h : Gap p L R a b) {i j : I} (hi : i ∈ L) (hj : j ∈ R) : i ≠ j := by
  rintro rfl
  exact (h.sep.not_ge ((h.right _ hj).trans (h.left _ hi)))

/-- A convenient uniform bound for the geometric sum across two
separated regions. -/
def across (q : ℝ) (d : ℕ) := q ^ d / (1 - q) ^ 2

theorem sum_inj_geom (f : I → ℕ) (hf : Set.InjOn f ↑L) (hq : 0 ≤ q) (hq' : q < 1) :
    ∑ i ∈ L, q ^ f i ≤ 1 / (1 - q) := by
  let n := L.sup f + 1
  have hs : L.image f ⊆ Finset.range n := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hi))
  rw [← Finset.sum_image hf (f := fun k => q ^ k)]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
  rw [le_div_iff₀ (sub_pos.mpr hq'), geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hq _)

theorem Gap.sum (h : Gap p L R a b) (hp : Function.Injective p)
    (hq : 0 ≤ q) (hq' : q < 1) :
    ∑ i ∈ L, ∑ j ∈ R, q ^ distance p i j ≤ across q (b - a).toNat := by
  let f i := (a - p i).toNat
  let g j := (p j - b).toNat
  have hf : Set.InjOn f ↑L := by
    intro i hi j hj he
    have := h.left i hi
    have := h.left j hj
    apply hp
    unfold f at he
    omega
  have hg : Set.InjOn g ↑R := by
    intro i hi j hj he
    have := h.right i hi
    have := h.right j hj
    apply hp
    unfold g at he
    omega
  have hd : 0 < 1 - q := sub_pos.mpr hq'
  calc
    _ = q ^ (b - a).toNat * (∑ i ∈ L, q ^ f i) * (∑ j ∈ R, q ^ g j) := by
      rw [Finset.mul_sum L, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => by rw [h.dist hi hj, pow_add, pow_add]
    _ ≤ q ^ (b - a).toNat * (1 / (1 - q)) * (1 / (1 - q)) := by
      gcongr
      · exact sum_inj_geom f hf hq hq'
      · exact sum_inj_geom g hg hq hq'
    _ = _ := by rw [across, mul_assoc, ← sq, div_pow, one_pow, ← mul_div_assoc, mul_one]

/-- A rate supplied to the radius estimate can be replaced by a
square root in the physical distance estimate. -/
theorem radius_decay {i j : I} {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ q ^ 2)
    (hq : 0 ≤ q) (hq' : q ≤ 1) : d ^ (radius p i j + 1) ≤ q ^ distance p i j := by
  refine (pow_le_pow_left₀ hd hd' _).trans ?_
  rw [← pow_mul]
  apply pow_le_pow_of_le_one hq hq'
  unfold radius
  omega

variable [Fintype I] [DecidableEq I] {H A : Matrix I I ℝ} {M t ρ β s r : ℝ}
    {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ]

/-- Correlation decay across the two regions for a given basis. -/
def Profile (p : I → ℤ) (L R : Finset I) (U : Modes H) (q : ℝ) : Prop :=
  ∀ i ∈ L, ∀ j ∈ R, U.overlap i j ≤ (2 * q ^ distance p i j) ^ 2

/-- One exceptional set controls the complete profile across the cut
with no volume or contact-size prefactor. -/
theorem profile_failure (hμ : ∀ k, ConditionalBound μ k (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hsβ : s < β)
    (hp : Function.Injective p) (ha : PathMatrix p A) (hg : Gap p L R a b)
    (ht : 0 < t) (ht' : t ≤ 1) (h : Hopping A (t ^ 2))
    (hr : 0 ≤ r) (hr' : r < 1) (hb : failureRate ρ β s t ≤ r ^ 2)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hd : decayRate M t ≤ q ^ 4) :
    μ {x | DiagonalBound A x M ∧ ∃ U : Modes (A + diagonal x), ¬ Profile p L R U q} ≤
      ENNReal.ofReal (across r (b - a).toNat) := by
  let E (i j : I) := {x | DiagonalBound A x M ∧ ∃ U : Modes (A + diagonal x),
      4 * decayRate M t ^ (radius p i j + 1) < U.overlap i j}
  have hm (i : I) (hi : i ∈ L) (j : I) (hj : j ∈ R) :
      μ (E i j) ≤ ENNReal.ofReal (r ^ distance p i j) :=
    (pair_failure hμ hρ hs hsβ hp ha (hg.ne hi hj) ht ht' h M).trans
      (ENNReal.ofReal_le_ofReal (radius_decay (failureRate_nonneg _ _ _ ht.le) hb hr hr'.le))
  refine (measure_mono ?_).trans
    ((measure_biUnion_finset_le L (fun i => ⋃ j ∈ R, E i j)).trans ?_)
  · rintro x ⟨hm', U, hu⟩
    unfold Profile at hu
    push Not at hu
    obtain ⟨i, hi, j, hj, hv⟩ := hu
    refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, Set.mem_iUnion.mpr
      ⟨j, Set.mem_iUnion.mpr ⟨hj, hm', U, lt_of_le_of_lt ?_ hv⟩⟩⟩⟩
    have hd' : decayRate M t ≤ (q ^ 2) ^ 2 := hd.trans_eq (by ring)
    have hh := radius_decay (p := p) (i := i) (j := j) (decayRate_nonneg M ht.le)
      hd' (sq_nonneg _) (pow_le_one₀ hq hq')
    rw [← pow_mul, mul_comm 2, pow_mul] at hh
    exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring)
  · refine (Finset.sum_le_sum fun i hi => (measure_biUnion_finset_le R (E i)).trans
      (Finset.sum_le_sum (hm i hi))).trans ?_
    simp_rw [← ENNReal.ofReal_sum_of_nonneg (s := R) (fun _ _ => pow_nonneg hr _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg hr _)]
    exact ENNReal.ofReal_le_ofReal (hg.sum hp hr hr')

end Bridge

end Mbl.Localization
