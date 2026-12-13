module

public import Mbl.Counting.QuasimodeLimits

/-!
# A single measured value suffices for separated readings

Distinct readings separated by at least δ occupy at most
1 + floor(r/δ) points in any closed interval of width r. Thus a single
charge value has uniformly positive mean weight in the tight case.
The readings need not be simple or lie on a common lattice.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting

open Matrix Finset Mbl.TraceBasis MeasureTheory Filter
open scoped Topology

variable {K I : Type*} {m : I → ℝ} {δ r : ℝ}

/-- Readings may be repeated. Distinct values have a common minimum
distance, with no restriction on how large the readings may be. -/
def SeparatedReadings (m : I → ℝ) (δ : ℝ) : Prop :=
  ∀ i j, m i ≠ m j → δ ≤ |m i - m j|

theorem separated_of_lattice (hδ : 0 < δ)
    (hm : ∀ i j, ∃ k : ℤ, m i - m j = δ * (k : ℝ)) : SeparatedReadings m δ := by
  intro i j hij
  obtain ⟨k, hk⟩ := hm i j
  have hn : k ≠ 0 := fun h => hij (sub_eq_zero.mp (hk.trans (by rw [h]; simp)))
  have hl : (1:ℤ) ≤ |k| := by
    have hx := abs_pos.mpr hn
    omega
  have hl' : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast hl
  rw [hk, abs_mul, abs_of_pos hδ]
  exact le_mul_of_one_le_right hδ.le hl'

variable [Fintype I]

private lemma cover_readings (hδ : 0 < δ) (hm : SeparatedReadings m δ) (r z : ℝ) :
    ∃ S : Finset ℝ, S.card ≤ ⌊r/δ⌋₊ + 1 ∧ ∀ j, z ≤ m j ∧ m j ≤ z+r → m j ∈ S := by
  let S := (univ.filter (fun j => z ≤ m j ∧ m j ≤ z+r)).image m
  have hs (x : ℝ) (hx : x ∈ S) : ∃ i, m i = x ∧ z ≤ x ∧ x ≤ z+r := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact ⟨i, rfl, (mem_filter.mp hi).2⟩
  refine ⟨S, ?_, fun j hj => mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩, rfl⟩⟩
  let f := fun x : ℝ => ⌊(x-z)/δ⌋₊
  refine le_trans (card_le_card_of_injOn (t := range (⌊r/δ⌋₊ + 1)) f ?_ ?_) (card_range _).le
  · intro x hx
    obtain ⟨i, _, _, hu⟩ := hs x hx
    exact mem_range.mpr (Nat.lt_succ_iff.mpr
      (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith : x-z ≤ r) hδ.le)))
  · intro x hx y hy he
    obtain ⟨i, rfl, hi, _⟩ := hs x hx
    obtain ⟨j, rfl, hj, _⟩ := hs y hy
    have h₁ := Nat.floor_le (div_nonneg (sub_nonneg.mpr hi) hδ.le)
    have h₂ := Nat.lt_floor_add_one ((m i-z)/δ)
    have h₃ := Nat.floor_le (div_nonneg (sub_nonneg.mpr hj) hδ.le)
    have h₄ := Nat.lt_floor_add_one ((m j-z)/δ)
    unfold f at he
    rw [he] at h₁ h₂
    by_contra hn
    refine (hm i j hn).not_gt (abs_lt.mpr ⟨?_, ?_⟩)
    · linarith [(le_div_iff₀ hδ).mp h₁, (div_lt_iff₀ hδ).mp h₄]
    · linarith [(le_div_iff₀ hδ).mp h₃, (div_lt_iff₀ hδ).mp h₂]

variable [Fintype K] [DecidableEq K] {P : I → Matrix K K ℂ} {U : Matrix K K ℂ}

theorem intervalPeak_single (hδ : 0 < δ) (hm : SeparatedReadings m δ) (hp : Projective P)
    (hU : U ∈ unitary (Matrix K K ℂ)) (i : K) (r : ℝ) :
    intervalPeak P m U i r ≤ (⌊r/δ⌋₊ + 1 : ℝ) * intervalPeak P m U i 0 := by
  have hn : 0 ≤ intervalPeak P m U i 0 :=
    Real.iSup_nonneg fun _ => sum_nonneg fun _ _ => sectorProb_nonneg hp U i _
  refine ciSup_le fun z => ?_
  obtain ⟨S,hs,hh⟩ := cover_readings hδ hm r z
  let F := univ.filter (fun j => z ≤ m j ∧ m j ≤ z+r)
  have hq : ∀ j ∈ F, m j ∈ S := fun j hj => hh j (mem_filter.mp hj).2
  rw [intervalProb, ← sum_fiberwise_of_maps_to hq]
  refine le_trans (b := ∑ _ ∈ S, intervalPeak P m U i 0) (sum_le_sum fun b _ => ?_) ?_
  · refine le_trans ?_ (grouped_le_intervalPeak hp m hU m (fun j k h => by simp [h]) i b)
    rw [grouped_prob]
    exact sum_le_sum_of_subset_of_nonneg
      (fun j hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩)
      (fun _ _ _ => sectorProb_nonneg hp U i _)
  · rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hn

/-- A maximum over bases obeys the same comparison. -/
theorem bestInterval_single (hδ : 0 < δ) (hm : SeparatedReadings m δ)
    (hp : Projective P) (H Q : Matrix K K ℂ) (η r : ℝ) :
    bestInterval P m H Q η r ≤ (⌊r/δ⌋₊ + 1 : ℝ) * bestInterval P m H Q η 0 := by
  have hn : 0 ≤ bestInterval P m H Q η 0 := by
    refine Real.sSup_nonneg ?_
    rintro _ ⟨V, _, rfl⟩
    refine div_nonneg (sum_nonneg fun _ _ => Real.iSup_nonneg fun _ => ?_) (by positivity)
    exact sum_nonneg fun _ _ => sectorProb_nonneg hp V _ _
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨V, hV, rfl⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mean_le_best hp hV m 0) (by positivity))
  rw [meanInterval, meanInterval, ← mul_div_assoc, Finset.mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => intervalPeak_single hδ hm hp hV.1 i r)
    (by positivity)

namespace QuasimodeBox

variable {V : Type*} {X : V → QuasimodeBox} {l : Filter V}
    {ν : ℝ → Measure ℝ} [∀ t, IsProbabilityMeasure (ν t)]

/-- Infimum over all positive energy tolerances, each held fixed while
the volume grows. -/
def single (X : V → QuasimodeBox) (l : Filter V) :=
  ⨅ η : Set.Ioi (0:ℝ), liminf (fun j => (X j).B η 0) l

namespace Weak

variable [l.IsCountablyGenerated] [l.NeBot] (h : Weak X l ν)
include h

theorem single_pos (ht : IsTightMeasureSet (Set.range ν)) (hδ : 0 < δ)
    (hm : ∀ᶠ j in l, SeparatedReadings (X j).m δ) : 0 < single X l := by
  obtain ⟨r,hr,hh⟩ := h.tight_uniform ht (by norm_num : (0:ℝ) < 1/2)
  let C : ℝ := ⌊r/δ⌋₊ + 1
  have hc : 0 < C := by unfold C; positivity
  refine lt_of_lt_of_le (by positivity : (0:ℝ) < (1/2)/C) (le_ciInf fun η => liminf_ge ?_)
  filter_upwards [hm, hh η η.property] with j hj hb
  rw [div_le_iff₀ hc, mul_comm]
  exact le_trans (by linarith [hb η le_rfl] : 1/2 ≤ (X j).B η r)
    (bestInterval_single hδ hj (X j).hp _ _ _ _)

theorem single_zero (hs : Escape.SlidesOut ν) : single X l = 0 := by
  have hn (η : Set.Ioi (0:ℝ)) : 0 ≤ liminf (fun j => (X j).B η 0) l :=
    liminf_ge (Eventually.of_forall fun j => (X j).B_nonneg η 0)
  refine le_antisymm (le_of_not_gt fun hp => ?_) (le_ciInf hn)
  obtain ⟨η,hη,hb⟩ := h.escape_uniform hs le_rfl (half_pos hp)
  have hh : single X l ≤ liminf (fun j => (X j).B η 0) l :=
    ciInf_le ⟨0,Set.forall_mem_range.mpr hn⟩ (⟨η,hη⟩ : Set.Ioi (0:ℝ))
  exact (half_lt_self hp).not_ge (hh.trans
    (liminf_le (hb.mono fun _ hj => (hj _ hη.le le_rfl).le)))

/-- The single-value test is equivalent to uniform tightness whenever
the limiting laws obey the tightness/escape dichotomy. -/
theorem tight_iff_single (hd : Escape.SlidesOut ν ∨ IsTightMeasureSet (Set.range ν))
    (hδ : 0 < δ) (hm : ∀ᶠ j in l, SeparatedReadings (X j).m δ) :
    IsTightMeasureSet (Set.range ν) ↔ 0 < single X l :=
  ⟨fun ht => h.single_pos ht hδ hm, fun hp => hd.resolve_left fun hs => hp.ne' (h.single_zero hs)⟩

end Weak
end QuasimodeBox
end Mbl.Counting
