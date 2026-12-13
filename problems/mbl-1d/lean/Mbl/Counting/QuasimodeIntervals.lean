module

public import Mbl.Counting.QuasimodeBins

/-!
# From charge intervals to individual bins

The interval that captures the most charge probability can depend on
the state. After fixing a common grid, every interval of one bin width
meets at most two bins, including when its endpoints are grid points.
At width zero we group equal readings and need only one bin.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting

open Matrix Finset Mbl.TraceBasis Mbl.Memory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {K I J : Type*} [Fintype K] [DecidableEq K] [Fintype I]
    {P : I → Matrix K K ℂ} {H U : Matrix K K ℂ} {r T η : ℝ}

/-- Probability of a closed interval of width r in a column of U. -/
def intervalProb (P : I → Matrix K K ℂ) (m : I → ℝ) (U : Matrix K K ℂ)
    (i : K) (r z : ℝ) :=
  ∑ j ∈ univ.filter (fun j => z ≤ m j ∧ m j ≤ z+r), sectorProb P U i j

/-- Best interval for each individual vector. -/
def intervalPeak (P : I → Matrix K K ℂ) (m : I → ℝ) (U : Matrix K K ℂ) (i : K) (r : ℝ) :=
  ⨆ z, intervalProb P m U i r z

def meanInterval (P : I → Matrix K K ℂ) (m : I → ℝ) (U : Matrix K K ℂ) (r : ℝ) :=
  (∑ i, intervalPeak P m U i r) / (Fintype.card K : ℝ)

lemma intervalProb_le (hp : Projective P) (hU : U ∈ unitary (Matrix K K ℂ))
    (m : I → ℝ) (i : K) (r z : ℝ) : intervalProb P m U i r z ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun j _ _ => sectorProb_nonneg hp U i j)).trans_eq (sectorProb_sum hp hU i)

theorem intervalProb_le_peak (hp : Projective P) (hU : U ∈ unitary (Matrix K K ℂ))
    (m : I → ℝ) (i : K) (r z : ℝ) : intervalProb P m U i r z ≤ intervalPeak P m U i r :=
  le_ciSup ⟨1, Set.forall_mem_range.mpr (intervalProb_le hp hU m i r)⟩ z

theorem intervalPeak_le_one (hp : Projective P) (hU : U ∈ unitary (Matrix K K ℂ))
    (m : I → ℝ) (i : K) (r : ℝ) : intervalPeak P m U i r ≤ 1 :=
  ciSup_le (intervalProb_le hp hU m i r)

theorem meanInterval_le_one (hp : Projective P) (hU : U ∈ unitary (Matrix K K ℂ))
    (m : I → ℝ) (r : ℝ) : meanInterval P m U r ≤ 1 := by
  have he := sum_le_sum (s := univ) fun i _ => intervalPeak_le_one hp hU m i r
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one] at he
  exact (div_le_div_of_nonneg_right he (by positivity : 0 ≤ (Fintype.card K : ℝ))).trans
    (div_self_le_one _)

variable [DecidableEq J]

private lemma fiber_peak (hp : Projective P) (U : Matrix K K ℂ) (i : K)
    (q : I → J) [Nonempty (Set.range q)] (a : J) :
    (∑ j ∈ univ.filter (fun j => q j = a), sectorProb P U i j) ≤
      univ.sup' univ_nonempty (sectorProb (grouped P (Set.rangeFactorization q)) U i) := by
  by_cases ha : a ∈ Set.range q
  · refine le_trans ?_ (le_sup' _ (mem_univ (⟨a,ha⟩ : Set.range q)))
    rw [grouped_prob]
    simp only [Subtype.ext_iff, Set.rangeFactorization_coe, le_refl]
  · have he : univ.filter (fun j => q j = a) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun j hj => ha ⟨j, (mem_filter.mp hj).2⟩
    rw [he, sum_empty]
    obtain ⟨b⟩ := ‹Nonempty (Set.range q)›
    exact (sectorProb_nonneg (grouped_projective hp _) U i b).trans (le_sup' _ (mem_univ b))

/-- A common partition into bins. Each charge interval of width r is
covered by at most N bins, which can be selected after seeing the interval. -/
theorem meanInterval_grouped (hp : Projective P) (m : I → ℝ) (U : Matrix K K ℂ)
    (q : I → J) [Nonempty (Set.range q)] {N : ℕ}
    (hc : ∀ z : ℝ, ∃ S : Finset J, S.card ≤ N ∧
      ∀ j, z ≤ m j ∧ m j ≤ z+r → q j ∈ S) :
    meanInterval P m U r ≤ N * meanPeak (grouped P (Set.rangeFactorization q)) U := by
  rw [meanInterval, meanPeak, ← mul_div_assoc, Finset.mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (by positivity)
  unfold intervalPeak
  refine ciSup_le fun z => ?_
  obtain ⟨S, hS, hs⟩ := hc z
  let F := univ.filter (fun j => z ≤ m j ∧ m j ≤ z+r)
  let B := univ.sup' univ_nonempty (sectorProb (grouped P (Set.rangeFactorization q)) U i)
  have hb : 0 ≤ B := by
    obtain ⟨b⟩ := ‹Nonempty (Set.range q)›
    exact (sectorProb_nonneg (grouped_projective hp _) U i b).trans (le_sup' _ (mem_univ b))
  have hq : ∀ j ∈ F, q j ∈ S := fun j hj => hs j (mem_filter.mp hj).2
  change (∑ j ∈ F, sectorProb P U i j) ≤ N * B
  rw [← sum_fiberwise_of_maps_to hq]
  refine le_trans (b := ∑ _ ∈ S, B) (sum_le_sum fun b _ => ?_) ?_
  · exact (sum_le_sum_of_subset_of_nonneg
      (fun j hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩)
      (fun j _ _ => sectorProb_nonneg hp U i j)).trans (fiber_peak hp U i q b)
  · rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) hb

/-- Index of the half-open bin with a given grid offset. -/
def bin (r u x : ℝ) := ⌊(x-u)/r⌋

lemma bin_width (hr : 0 < r) {u x y : ℝ} (h : bin r u x = bin r u y) :
    |x-y| ≤ r := by
  have h₁ := Int.floor_le ((x-u)/r)
  have h₂ := Int.lt_floor_add_one ((x-u)/r)
  have h₃ := Int.floor_le ((y-u)/r)
  have h₄ := Int.lt_floor_add_one ((y-u)/r)
  unfold bin at h
  rw [h] at h₁ h₂
  rw [abs_le]
  constructor
  · linarith [(le_div_iff₀ hr).mp h₁, (div_lt_iff₀ hr).mp h₄]
  · linarith [(le_div_iff₀ hr).mp h₃, (div_lt_iff₀ hr).mp h₂]

lemma bin_cover (hr : 0 < r) (u z x : ℝ) (hx : z ≤ x ∧ x ≤ z+r) :
    bin r u x ∈ ({bin r u z, bin r u z + 1} : Finset ℤ) := by
  have hl : bin r u z ≤ bin r u x :=
    Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub hx.1 le_rfl) hr.le)
  have hh : bin r u x ≤ bin r u z + 1 := by
    rw [bin, bin, ← Int.floor_add_one]
    apply Int.floor_mono
    rw [div_le_iff₀ hr, add_mul, div_mul_cancel₀ _ hr.ne']
    linarith [hx.2]
  rw [mem_insert, mem_singleton]
  omega

end Mbl.Counting
