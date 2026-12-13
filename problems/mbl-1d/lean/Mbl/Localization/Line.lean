module

public import Mbl.Localization.Correlator
public import Mathlib.Data.Int.Interval

/-!
# Uniform geometry for finite subsets of the line

A pair of distinct sites determines the largest common radius for
disjoint windows. At most four sites have any one radius relative to
a fixed center. This removes the total chain length from the summation
of the estimates for pairs.

-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Finset Matrix MeasureTheory
open scoped ENNReal

variable {I : Type*} {p : I → ℤ} {A : Matrix I I ℝ} {i j : I}

/-- Distance between two sites at integer positions. -/
def distance (p : I → ℤ) (i j : I) : ℕ := (p i - p j).natAbs

/-- Largest equal radius with disjoint integer intervals around distinct sites. -/
def radius (p : I → ℤ) (i j : I) : ℕ := (distance p i j - 1) / 2

@[simp] theorem distance_self (p : I → ℤ) (i : I) : distance p i i = 0 := by simp [distance]

theorem distance_symm (p : I → ℤ) (i j : I) : distance p i j = distance p j i := by
  unfold distance
  omega

theorem distance_triangle (p : I → ℤ) (i j k : I) :
    distance p i k ≤ distance p i j + distance p j k := by
  unfold distance
  omega

/-- Only nearest-neighbor entries can be nonzero away from the diagonal. -/
def PathMatrix (p : I → ℤ) (A : Matrix I I ℝ) : Prop :=
  ∀ i j, A i j ≠ 0 → distance p i j ≤ 1

theorem PathMatrix.oneStep (h : PathMatrix p A) (i : I) : OneStep A (distance p i) :=
  fun j k hne => (distance_triangle p i j k).trans (Nat.add_le_add_left (h j k hne) _)

theorem radius_bounds (hp : Function.Injective p) (hij : i ≠ j) :
    2 * radius p i j + 1 ≤ distance p i j ∧ distance p i j ≤ 2 * radius p i j + 2 := by
  have h := hp.ne hij
  unfold radius distance
  omega

variable [Fintype I]

theorem pair_disjoint (hp : Function.Injective p) (hij : i ≠ j) :
    Disjoint (window (distance p i) (radius p i j)) (window (distance p j) (radius p i j)) := by
  refine Finset.disjoint_left.mpr fun k hk hl => ?_
  have ht := distance_triangle p i k j
  rw [distance_symm p k j] at ht
  have h := (radius_bounds hp hij).1
  rw [mem_window] at hk hl
  omega

theorem window_card (hp : Function.Injective p) (i : I) (r : ℕ) :
    (window (distance p i) r).card ≤ 2 * r + 1 := by
  let s := Finset.Icc (p i - r) (p i + r)
  have hin : Set.MapsTo p ↑(window (distance p i) r) ↑s := by
    intro j hj
    have h := mem_window.mp hj
    unfold distance at h
    exact Finset.mem_Icc.mpr (by omega)
  refine (Finset.card_le_card_of_injOn p hin hp.injOn).trans ?_
  unfold s
  rw [Int.card_Icc]
  omega

theorem shell_card (hp : Function.Injective p) (i : I) (r : ℕ) :
    (shell (distance p i) r).card ≤ 2 := by
  let s : Finset ℤ := {p i - (r + 1 : ℤ), p i + (r + 1 : ℤ)}
  have hin : Set.MapsTo p ↑(shell (distance p i) r) ↑s := by
    intro j hj
    have h := mem_shell.mp hj
    unfold distance at h
    simp only [s, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    omega
  refine (Finset.card_le_card_of_injOn p hin hp.injOn).trans ?_
  exact (Finset.card_insert_le _ _).trans (by simp)

variable [DecidableEq I]

theorem radius_card (hp : Function.Injective p) (i : I) (r : ℕ) :
    ((Finset.univ.erase i).filter fun j => radius p i j = r).card ≤ 4 := by
  refine (Finset.card_le_card (t := shell (distance p i) (2 * r) ∪
    shell (distance p i) (2 * r + 1)) ?_).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (shell_card hp _ _) (shell_card hp _ _)))
  intro j hj
  obtain ⟨hj, he⟩ := Finset.mem_filter.mp hj
  have hb := radius_bounds hp (Finset.mem_erase.mp hj).1.symm
  rw [Finset.mem_union, mem_shell, mem_shell]
  omega

/-- The geometric series for all other sites has a uniform bound. -/
theorem sum_radius_le (hp : Function.Injective p) (i : I) {b : ℝ}
    (hb : 0 ≤ b) (hb' : b < 1) :
    ∑ j ∈ Finset.univ.erase i, b ^ (radius p i j + 1) ≤ 4 * b / (1 - b) := by
  let s := Finset.univ.erase i
  let n := s.sup (radius p i) + 1
  have hd : ∀ j ∈ s, radius p i j ∈ Finset.range n :=
    fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hj))
  rw [← Finset.sum_fiberwise_of_maps_to' hd (fun r => b ^ (r + 1))]
  calc
    _ ≤ ∑ r ∈ Finset.range n, 4 * b ^ (r + 1) := by
      refine Finset.sum_le_sum fun r _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast radius_card hp i r) (by positivity)
    _ ≤ _ := by
      simp only [pow_succ', ← mul_assoc, ← Finset.mul_sum]
      rw [le_div_iff₀ (sub_pos.mpr hb'), mul_assoc, geom_sum_mul_neg]
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ (pow_nonneg hb n))
        (by positivity : 0 ≤ 4 * b)).trans_eq (mul_one _)

/-- In a chain a per-edge bound costs at most a factor of two. -/
theorem PathMatrix.hopping (ha : PathMatrix p A) (hp : Function.Injective p)
    {g : ℝ} (hg : 0 ≤ g) (h : ∀ i j, i ≠ j → |A i j| ≤ g / 2) : Hopping A g := by
  intro i
  let s := (Finset.univ.erase i).filter fun j => A i j ≠ 0
  have hsub : s ⊆ shell (distance p i) 0 := by
    intro j hj
    obtain ⟨hj, he⟩ := Finset.mem_filter.mp hj
    have hn := (radius_bounds hp (Finset.mem_erase.mp hj).1.symm).1
    have hd := ha i j he
    exact mem_shell.mpr (by omega)
  have hcard : (s.card : ℝ) ≤ 2 := by
    exact_mod_cast (Finset.card_le_card hsub).trans (shell_card hp i 0)
  calc
    _ = ∑ j ∈ s, |A i j| := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun j hj hn => ?_).symm
      have hz : A i j = 0 := by_contra fun hne => hn (Finset.mem_filter.mpr ⟨hj, hne⟩)
      rw [hz, abs_zero]
    _ ≤ ∑ _j ∈ s, g / 2 := Finset.sum_le_sum fun j hj =>
      h i j (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1.symm
    _ ≤ g := by
      rw [Finset.sum_const, nsmul_eq_mul]
      nlinarith

end Mbl.Localization
