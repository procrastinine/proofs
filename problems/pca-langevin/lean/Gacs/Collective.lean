import Gacs.ToomTorus

/-!
# Collective readout on the torus

If at least half the bits on a row are wrong, then either a separator occurs or there are
disjoint sets of faulty updates explaining a total of at least one sixty-fourth of the row
length in faults. The same is true on the graph of any function from columns to rows.
We sum over the disjoint sets by induction over the available roots, retaining the cost of
each required fault. A union over rows then bounds the probability of an incorrect majority
on the entire torus. Ties count against the decoder. All bounds are on outer probabilities.
-/

open MeasureTheory
open scoped ENNReal

namespace Gacs.Toom

section Packing

variable {ι α : Type*} [DecidableEq ι] [DecidableEq α]

/-- Visit witnesses in decreasing order of size. Each selected witness can account for at
most `K` times its cardinality in queries, including its own query. -/
theorem pack_disjoint (s : Finset ι) (f : ι → Finset α) (K : ℕ)
    (hne : ∀ i ∈ s, (f i).Nonempty)
    (hc : ∀ i ∈ s, ∀ a : Finset ι, a ⊆ s →
      (∀ j ∈ a, (f j).card ≤ (f i).card ∧ ¬Disjoint (f i) (f j)) →
      a.card ≤ K * (f i).card) :
    ∃ a : Finset ι, a ⊆ s ∧ (a : Set ι).PairwiseDisjoint f ∧
      s.card ≤ K * ∑ i ∈ a, (f i).card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | h
    · exact ⟨∅, by simp⟩
    obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun j => (f j).card) h
    let p := fun j => Disjoint (f i) (f j)
    let r := s.filter p
    have hr : r ⊆ s := Finset.filter_subset _ _
    have hni : i ∉ r := by
      intro hmem
      exact (hne i hi).ne_empty ((Finset.disjoint_self_iff_empty _).mp
        (Finset.mem_filter.mp hmem).2)
    obtain ⟨a, ha, hd, hsize⟩ := ih r ⟨hr, fun hsub => hni (hsub hi)⟩
      (fun j hj => hne j (hr hj))
      (fun j hj b hb => hc j (hr hj) b (hb.trans hr))
    have he := hc i hi (s.filter fun j => ¬p j) (Finset.filter_subset _ _) (by
      intro j hj
      obtain ⟨hj', hnj⟩ := Finset.mem_filter.mp hj
      exact ⟨hmax j hj', hnj⟩)
    refine ⟨insert i a, Finset.insert_subset hi (ha.trans hr), ?_, ?_⟩
    · intro j hj k hk hjk
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact (Finset.mem_filter.mp (ha ((Finset.mem_insert.mp hk).resolve_left hjk.symm))).2
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact Disjoint.symm (Finset.mem_filter.mp (ha hj')).2
      exact hd hj' hk' hjk
    · rw [Finset.sum_insert (show i ∉ a from fun hi' => hni (ha hi')), Nat.mul_add]
      have heq : r.card + (s.filter fun j => ¬p j).card = s.card :=
        Finset.card_filter_add_card_filter_not p
      omega

/-- `B` consists of faults already required. At the roots of `s` one may pick further
witnesses, disjoint from one another and from `B`, to reach a prescribed total size. -/
def packEvent {Ω : Type*} (Θ : Ω → Set α) (C : ι → ℕ → Finset (Finset α))
    (m : ℕ) (s : Finset ι) (B : Finset α) : Set Ω :=
  {ω | (∀ p ∈ B, p ∈ Θ ω) ∧ ∃ (a : Finset ι) (f : ι → Finset α),
    a ⊆ s ∧ (a : Set ι).PairwiseDisjoint f ∧
    (∀ i ∈ a, (∃ n : ℕ, f i ∈ C i n) ∧ Disjoint B (f i) ∧ ∀ p ∈ f i, p ∈ Θ ω) ∧
    m ≤ 64 * (B.card + ∑ i ∈ a, (f i).card)}

variable {Ω : Type*} (Θ : Ω → Set α) (C : ι → ℕ → Finset (Finset α))

theorem packEvent_insert (m : ℕ) {s : Finset ι} {i : ι} (B : Finset α) :
    packEvent Θ C m (insert i s) B ⊆ packEvent Θ C m s B ∪
      ⋃ n, ⋃ F ∈ (C i n).filter (Disjoint B), packEvent Θ C m s (B ∪ F) := by
  rintro ω ⟨hB, a, f, ha, hd, hf, hsize⟩
  by_cases hi : i ∈ a
  · right
    obtain ⟨⟨n, hn⟩, hb, hF⟩ := hf i hi
    refine Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion₂.mpr
      ⟨f i, Finset.mem_filter.mpr ⟨hn, hb⟩, ?_⟩⟩
    refine ⟨?_, a.erase i, f, ?_, ?_, ?_, ?_⟩
    · intro p hp
      exact (Finset.mem_union.mp hp).elim (hB p) (hF p)
    · intro j hj
      obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
      exact (Finset.mem_insert.mp (ha hj)).resolve_left hne
    · intro j hj k hk hjk
      exact hd (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hk).2 hjk
    · intro j hj
      obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
      obtain ⟨hC, hBj, hΘ⟩ := hf j hj
      exact ⟨hC, Finset.disjoint_union_left.mpr ⟨hBj, hd hi hj hne.symm⟩, hΘ⟩
    · rw [Finset.card_union_of_disjoint hb]
      have := a.sum_erase_add (fun j => (f j).card) hi
      omega
  · left
    refine ⟨hB, a, f, ?_, hd, hf, hsize⟩
    intro j hj
    exact (Finset.mem_insert.mp (ha hj)).resolve_left (by rintro rfl; contradiction)

private theorem tilt64 {m b : ℕ} (h : m ≤ 64 * b) :
    1 ≤ ENNReal.ofReal (99 / 100) ^ m * 2 ^ b := by
  have h99 : ENNReal.ofReal (99 / 100) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hc : 1 ≤ ENNReal.ofReal (99 / 100) ^ 64 * 2 := by
    have ht : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [ht, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  calc
    1 ≤ (ENNReal.ofReal (99 / 100) ^ 64 * 2) ^ b := one_le_pow₀ hc
    _ = ENNReal.ofReal (99 / 100) ^ (64 * b) * 2 ^ b := by rw [mul_pow, pow_mul]
    _ ≤ _ := mul_le_mul_left (pow_le_pow_of_le_one (by positivity) h99 h) _


/-- A bound for the event of finding enough disjoint witnesses. The factor 2 in the
modified noise parameter pays for the total size, and the sum at each root also includes
the option of skipping it. No independence or measurability is required. -/
theorem measure_packEvent_le [MeasurableSpace Ω] (P : Measure Ω) {ε : ℝ≥0∞}
    (hΘ : ∀ F : Finset α, P {ω | ∀ p ∈ F, p ∈ Θ ω} ≤ ε ^ F.card)
    (hε : 26 ^ 8 * (2 * ε) ≤ 2⁻¹)
    (hC : ∀ i n, (C i n).card ≤ 2 * 26 ^ (8 * n))
    (hF : ∀ i n, ∀ F ∈ C i n, F.card = n + 1)
    (m : ℕ) (s : Finset ι) (B : Finset α) :
    P (packEvent Θ C m s B) ≤
      ENNReal.ofReal (99 / 100) ^ m * (2 * ε) ^ B.card * (1 + 4 * (2 * ε)) ^ s.card := by
  induction s using Finset.induction_on generalizing B with
  | empty =>
    by_cases h : m ≤ 64 * B.card
    · simp only [Finset.card_empty, pow_zero, mul_one]
      calc
        P (packEvent Θ C m ∅ B) ≤ P {ω | ∀ p ∈ B, p ∈ Θ ω} := by
          apply measure_mono
          exact fun _ hω => hω.1
        _ ≤ ε ^ B.card := hΘ _
        _ = 1 * ε ^ B.card := (one_mul _).symm
        _ ≤ _ := by rw [mul_pow, ← mul_assoc]; exact mul_le_mul_left (tilt64 h) _
    · have he : packEvent Θ C m ∅ B = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro ω ⟨_, a, f, ha, _, _, hsize⟩
        have : a = ∅ := Finset.subset_empty.mp ha
        simp [this] at hsize
        exact h hsize
      rw [he, measure_empty]
      exact zero_le
  | @insert i s hi ih =>
    let T := ENNReal.ofReal (99 / 100) ^ m * (2 * ε) ^ B.card * (1 + 4 * (2 * ε)) ^ s.card
    let U (n : ℕ) := ⋃ F ∈ (C i n).filter (Disjoint B), packEvent Θ C m s (B ∪ F)
    have hu (n : ℕ) : P (U n) ≤ T * (2 * 26 ^ (8 * n) * (2 * ε) ^ (n + 1)) := by
      calc
        P (U n) ≤ ∑ F ∈ (C i n).filter (Disjoint B), P (packEvent Θ C m s (B ∪ F)) :=
          measure_biUnion_finset_le _ _
        _ ≤ ∑ _F ∈ (C i n).filter (Disjoint B), T * (2 * ε) ^ (n + 1) := by
          refine Finset.sum_le_sum fun F hf => (ih _).trans (le_of_eq ?_)
          obtain ⟨hmem, hd⟩ := Finset.mem_filter.mp hf
          rw [Finset.card_union_of_disjoint hd, hF i n F hmem, pow_add]
          unfold T
          ac_rfl
        _ = ((C i n).filter (Disjoint B)).card * (T * (2 * ε) ^ (n + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * 26 ^ (8 * n)) * (T * (2 * ε) ^ (n + 1)) := by
          apply mul_le_mul_left
          exact_mod_cast (Finset.card_filter_le (C i n) (Disjoint B)).trans (hC i n)
        _ = _ := by ac_rfl
    calc
      _ ≤ P (packEvent Θ C m s B ∪ ⋃ n, U n) := measure_mono (packEvent_insert Θ C m B)
      _ ≤ P (packEvent Θ C m s B) + P (⋃ n, U n) := measure_union_le _ _
      _ ≤ T + ∑' n, P (U n) := add_le_add (ih B) (measure_iUnion_le U)
      _ ≤ T + ∑' n : ℕ, T * (2 * 26 ^ (8 * n) * (2 * ε) ^ (n + 1)) :=
        add_le_add_right (tsum_le_tsum hu) _
      _ ≤ T + T * (4 * (2 * ε)) := by
        rw [ENNReal.tsum_mul_left]
        exact add_le_add_right (mul_le_mul_right (peierls_sum_le hε) _) _
      _ = _ := by
        rw [Finset.card_insert_of_notMem hi, pow_succ]
        unfold T
        rw [← mul_assoc _ ((1 + 4 * (2 * ε)) ^ s.card), mul_add _ 1, mul_one]

end Packing


/-- A site in each column. A horizontal row is the case of a constant `y`. -/
def probe {m : ℕ} [NeZero m] (t : ℕ) (y : ZMod m → ZMod m) (x : ZMod m) : Pt :=
  (t, x.val, (y x).val)

abbrev TorusPoint (m : ℕ) := ℕ × (ZMod m × ZMod m)

/-- Project candidate sets, keeping only those for which no two faults coincide. -/
def probeCand {m : ℕ} [NeZero m] (t : ℕ) (y : ZMod m → ZMod m) (x : ZMod m)
    (n : ℕ) : Finset (Finset (TorusPoint m)) :=
  ((Cand (n+1) (probe t y x)).image (fun F => F.image (ptProj m))).filter
    (fun B => B.card = n + 1)

section Geometry
variable {m : ℕ} [NeZero m] {t : ℕ} {y : ZMod m → ZMod m}

theorem card_probeCand_le (t : ℕ) (y : ZMod m → ZMod m) (x : ZMod m) (n : ℕ) :
    (probeCand t y x n).card ≤ 2 * 26 ^ (8 * n) := by
  apply (Finset.card_filter_le _ _).trans
  apply Finset.card_image_le.trans
  simpa only [Nat.add_sub_cancel] using card_Cand_le (n+1) (probe t y x)

theorem card_of_mem_probeCand {x : ZMod m} {n : ℕ} {B : Finset (TorusPoint m)}
    (h : B ∈ probeCand t y x n) : B.card = n + 1 := (Finset.mem_filter.mp h).2

/-- The first coordinate of a candidate fault is within `8(n-1)` of the root, for
a witness of size `n`. The displacement is computed before projection. -/
theorem probe_displacement {x : ZMod m} {n : ℕ} {B : Finset (TorusPoint m)}
    (h : B ∈ probeCand t y x n) {p : TorusPoint m} (hp : p ∈ B) :
    ∃ d : ℤ, -(8 * (n : ℤ)) ≤ d ∧ d ≤ 8 * (n : ℤ) ∧ p.2.1 = x + d := by
  obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).1
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨U, hU, hs⟩ := (mem_Cand.mp hF).1
  have h1 := (reach_spread hU q (hs hq) _ (self_mem_of_mem_reach hU)).2.1
  have h2 := (reach_spread hU _ (self_mem_of_mem_reach hU) q (hs hq)).2.1
  simp only [probe, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat] at h1 h2
  refine ⟨q.2.1 - x.val, by omega, by omega, ?_⟩
  simp [ptProj, torusProj]

theorem count_intersections {s : Finset (ZMod m)} {f : ZMod m → Finset (TorusPoint m)}
    (h : ∀ x ∈ s, ∃ n, f x ∈ probeCand t y x n)
    {i : ZMod m} (hi : i ∈ s) (a : Finset (ZMod m)) (ha : a ⊆ s)
    (hcoll : ∀ j ∈ a, (f j).card ≤ (f i).card ∧ ¬Disjoint (f i) (f j)) :
    a.card ≤ 32 * (f i).card := by
  obtain ⟨n, hn⟩ := h i hi
  have hn' := card_of_mem_probeCand hn
  let r := Finset.Icc (-(16 * (n : ℤ))) (16 * (n : ℤ))
  have hsub : a ⊆ r.image (fun d : ℤ => i + d) := by
    intro j hj
    obtain ⟨k, hk⟩ := h j (ha hj)
    have hk' := card_of_mem_probeCand hk
    obtain ⟨hsize, hd⟩ := hcoll j hj
    obtain ⟨p, hpi, hpj⟩ := Finset.not_disjoint_iff.mp hd
    obtain ⟨u, hu, hu', hp⟩ := probe_displacement hn hpi
    obtain ⟨v, hv, hv', hq⟩ := probe_displacement hk hpj
    refine Finset.mem_image.mpr ⟨u-v, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [Int.cast_sub, ← add_sub_assoc, ← hp, hq, add_sub_cancel_right]
  apply (Finset.card_le_card hsub).trans
  apply Finset.card_image_le.trans
  unfold r
  rw [Int.card_Icc, hn']
  omega

end Geometry


end Gacs.Toom

namespace Gacs
open Toom

variable {m : ℕ} [NeZero m]

/-- A tie or a wrong majority on a fixed set of one site per column. -/
def probeFailure (c : ZMod m × ZMod m → Bool) (y : ZMod m → ZMod m) : Prop :=
  m ≤ 2 * (Finset.univ.filter fun i => c (i, y i) = false).card

/-- A tie or a wrong majority on the entire square. -/
def majorityFailure (c : ZMod m × ZMod m → Bool) : Prop :=
  m * m ≤ 2 * (Finset.univ.filter fun p => c p = false).card

theorem failure_has_row {c : ZMod m × ZMod m → Bool} (h : majorityFailure c) :
    ∃ j : ZMod m, probeFailure c (fun _ => j) := by
  let f (j : ZMod m) := (Finset.univ.filter fun i => c (i, j) = false).card
  have hs : (Finset.univ.filter fun p => c p = false).card = ∑ j, f j := by
    simp only [f, Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_comm
  unfold majorityFailure at h
  rw [hs, Finset.mul_sum] at h
  by_contra! hn
  have hlt : ∑ j, 2 * f j < ∑ _j : ZMod m, m :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ =>
      lt_of_not_ge (hn j)
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at hlt
  exact hlt.not_ge h

variable {Ω : Type*}
variable (Θ : Ω → Set (TorusPoint m)) (ζ : Ω → History (ZMod m × ZMod m) Bool)

/-- Away from the common separator, failure requires a disjoint set of witnesses with
at least `m/64` faults in total. -/
theorem probeFailure_packs (hm : 2 ≤ m) {ω : Ω} (h0 : ζ ω 0 = fun _ => true)
    (hstep : ∀ (t : ℕ) (i : ZMod m × ZMod m),
      (t, i) ∉ Θ ω → necStepTorus m (ζ ω t) i = true → ζ ω (t + 1) i = true)
    (t : ℕ) (y : ZMod m → ZMod m) (hf : probeFailure (ζ ω (t+1)) y)
    (hb : ω ∉ torusBlockEvent Θ t) :
    ω ∈ packEvent Θ (probeCand t y) m Finset.univ ∅ := by
  let s := Finset.univ.filter fun i => ζ ω (t+1) (i, y i) = false
  have he : ∀ i ∈ s, ∃ B : Finset (TorusPoint m),
      (∃ n, B ∈ probeCand t y i n) ∧ ∀ p ∈ B, p ∈ Θ ω := by
    intro i hi
    have hx : ζ ω (t+1) (torusProj m (i.val, (y i).val)) = false := by
      simpa [torusProj] using (Finset.mem_filter.mp hi).2
    rcases torus_defect_explained hm (fun j => congrFun h0 j) hstep hx with
      ⟨n, hn, F, hF, _, hinj, hFΘ⟩ | ⟨G, hG, hG'⟩
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      refine ⟨F.image (ptProj m), ⟨k, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩, ?_⟩
      · exact Finset.mem_image.mpr ⟨F, hF, rfl⟩
      · rw [Finset.card_image_of_injOn hinj, card_of_mem_Cand hF]
      · intro p hp
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        exact hFΘ q hq
    · exact (hb (Set.mem_iUnion₂.mpr ⟨G, hG, hG'⟩)).elim
  choose! f hC hΘ using he
  have hne (i) (hi : i ∈ s) : (f i).Nonempty := by
    obtain ⟨n, hn⟩ := hC i hi
    rw [← Finset.card_pos, card_of_mem_probeCand hn]
    omega
  obtain ⟨a, ha, hd, hsize⟩ := pack_disjoint s f 32 hne
    (fun _ hi => count_intersections hC hi)
  refine ⟨by simp, a, f, Finset.subset_univ _, hd, ?_, ?_⟩
  · intro i hi
    exact ⟨hC i (ha hi), by simp, hΘ i (ha hi)⟩
  · change m ≤ 2 * s.card at hf
    rw [Finset.card_empty, zero_add]
    omega


variable [MeasurableSpace Ω] (P : Measure Ω)

/-- Product rate sufficient for the two explicit exponential bounds below. -/
noncomputable def collectiveRate : ℝ≥0∞ := ENNReal.ofReal (1 / 52) ^ 12

private theorem collective_small : 26 ^ 8 * (2 * collectiveRate) ≤ 2⁻¹ := by
  have h := ENNReal.ofReal_le_ofReal
    (show (26 : ℝ)^8 * (2 * (1/52 : ℝ)^12) ≤ 2⁻¹ by norm_num)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_inv_of_pos (by norm_num)] at h
  norm_num only [ENNReal.ofReal_ofNat, collectiveRate] at h ⊢
  exact h

theorem measure_probe_pack_le
    (hΘ : ∀ A : Finset (TorusPoint m), P {ω | ∀ p ∈ A, p ∈ Θ ω} ≤ collectiveRate ^ A.card)
    (t : ℕ) (y : ZMod m → ZMod m) :
    P (packEvent Θ (probeCand t y) m Finset.univ ∅) ≤ ENNReal.ofReal (199 / 200) ^ m := by
  have h := measure_packEvent_le Θ (probeCand t y) P hΘ collective_small
    (card_probeCand_le t y) (fun _ _ _ => card_of_mem_probeCand) m Finset.univ ∅
  rw [Finset.card_univ, ZMod.card, Finset.card_empty, pow_zero, mul_one, ← mul_pow] at h
  refine h.trans (pow_le_pow_left₀ (by positivity) ?_ m)
  have he := ENNReal.ofReal_le_ofReal
    (show (99/100 : ℝ) * (1 + 4 * (2 * (1/52 : ℝ)^12)) ≤ 199/200 by norm_num)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity)] at he
  norm_num only [ENNReal.ofReal_ofNat, ENNReal.ofReal_one] at he
  exact he

omit [NeZero m] in
/-- A block anywhere on the torus is counted only once, even when testing many rows. -/
theorem measure_separator_exp (hm : 2 ≤ m)
    (hΘ : ∀ A : Finset (TorusPoint m), P {ω | ∀ p ∈ A, p ∈ Θ ω} ≤ collectiveRate ^ A.card)
    (t : ℕ) : P (torusBlockEvent Θ t) ≤
      ((t + m) * (m * m) : ℕ) * ENNReal.ofReal (1 / 2) ^ m := by
  refine (measure_torusBlockEvent_le hm P Θ hΘ t).trans ?_
  rw [Nat.cast_mul, mul_assoc]
  apply mul_le_mul_right
  have hr : ENNReal.ofReal (1/52) ≤ 1 := by norm_num
  have hr' : collectiveRate ^ ((m+11)/12) ≤ ENNReal.ofReal (1/52) ^ m := by
    unfold collectiveRate
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (by positivity) hr (by omega)
  have hx : (13 ^ (m - 1) * 2 ^ m : ℕ) ≤ 26 ^ m := by
    rw [show (26 : ℕ) = 13 * 2 from rfl, mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le m 1))
  have hz : (26 : ℝ≥0∞) * ENNReal.ofReal (1/52) = ENNReal.ofReal (1/2) := by
    rw [← show ENNReal.ofReal 26 = 26 by norm_num,
      ← ENNReal.ofReal_mul (by positivity)]
    norm_num
  calc
    _ ≤ (26 : ℝ≥0∞) ^ m * ENNReal.ofReal (1/52) ^ m :=
      mul_le_mul' (by exact_mod_cast hx) hr'
    _ = _ := by rw [← mul_pow, hz]

/-- The majority on any predetermined choice of one cell per column is exponentially
reliable for exponentially long times. Take `y` constant to read one row. -/
theorem toom_nec_torus_probe_majority (hm : 2 ≤ m)
    (hΘ : ∀ A : Finset (TorusPoint m), P {ω | ∀ p ∈ A, p ∈ Θ ω} ≤ collectiveRate ^ A.card)
    (h0 : ∀ᵐ ω ∂P, ζ ω 0 = fun _ => true)
    (hstep : ∀ᵐ ω ∂P, ∀ (t : ℕ) (i : ZMod m × ZMod m),
      (t, i) ∉ Θ ω → necStepTorus m (ζ ω t) i = true → ζ ω (t + 1) i = true)
    (t : ℕ) (y : ZMod m → ZMod m) :
    P {ω | probeFailure (ζ ω (t+1)) y} ≤ ENNReal.ofReal (199 / 200) ^ m +
      ((t + m) * (m * m) : ℕ) * ENNReal.ofReal (1/2) ^ m := by
  calc
    _ ≤ P (packEvent Θ (probeCand t y) m Finset.univ ∅ ∪ torusBlockEvent Θ t) := by
      refine measure_mono_ae ?_
      filter_upwards [h0, hstep] with ω hω hs
      intro hf
      exact or_iff_not_imp_right.mpr (probeFailure_packs Θ ζ hm hω hs t y hf)
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add
      (measure_probe_pack_le Θ P hΘ t y) (measure_separator_exp Θ P hm hΘ t))

/-- The same guarantee for the whole array. The second term is common to all rows. -/
theorem toom_nec_torus_majority (hm : 2 ≤ m)
    (hΘ : ∀ A : Finset (TorusPoint m), P {ω | ∀ p ∈ A, p ∈ Θ ω} ≤ collectiveRate ^ A.card)
    (h0 : ∀ᵐ ω ∂P, ζ ω 0 = fun _ => true)
    (hstep : ∀ᵐ ω ∂P, ∀ (t : ℕ) (i : ZMod m × ZMod m),
      (t, i) ∉ Θ ω → necStepTorus m (ζ ω t) i = true → ζ ω (t + 1) i = true)
    (t : ℕ) : P {ω | majorityFailure (ζ ω (t+1))} ≤
      m * ENNReal.ofReal (199 / 200) ^ m +
      ((t + m) * (m * m) : ℕ) * ENNReal.ofReal (1/2) ^ m := by
  let U := fun j : ZMod m => packEvent Θ (probeCand t (fun _ => j)) m Finset.univ ∅
  calc
    _ ≤ P ((⋃ j, U j) ∪ torusBlockEvent Θ t) := by
      refine measure_mono_ae ?_
      filter_upwards [h0, hstep] with ω hω hs
      intro hf
      obtain ⟨j, hj⟩ := failure_has_row hf
      exact or_iff_not_imp_right.mpr fun hb =>
        Set.mem_iUnion.mpr ⟨j, probeFailure_packs Θ ζ hm hω hs t _ hj hb⟩
    _ ≤ _ := by
      refine (measure_union_le _ _).trans (add_le_add ?_ (measure_separator_exp Θ P hm hΘ t))
      calc
        _ ≤ ∑' j, P (U j) := measure_iUnion_le U
        _ ≤ ∑' _j : ZMod m, ENNReal.ofReal (199/200) ^ m :=
          tsum_le_tsum fun j => measure_probe_pack_le Θ P hΘ t (fun _ => j)
        _ = _ := by rw [tsum_fintype, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]


omit [NeZero m] [MeasurableSpace Ω] in
theorem torusBlockEvent_mono {t H : ℕ} (ht : t ≤ H) :
    torusBlockEvent Θ t ⊆ torusBlockEvent Θ H := by
  intro ω hω
  obtain ⟨G, hg, he⟩ := Set.mem_iUnion₂.mp hω
  refine Set.mem_iUnion₂.mpr ⟨G, ?_, he⟩
  unfold blockFamily at hg ⊢
  obtain ⟨a, ha, hb⟩ := Finset.mem_biUnion.mp hg
  obtain ⟨ht', hc⟩ := Finset.mem_product.mp ha
  exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_product.mpr
    ⟨Finset.range_mono (Nat.add_le_add_right ht m) ht', hc⟩, hb⟩

/-- In one random history, bound the probability that the majority on any row or the whole
array fails at any of the first `H` positive times. The separator is common to all these
queries, so its coefficient grows linearly in the time horizon. -/
theorem toom_nec_torus_majority_until (hm : 2 ≤ m)
    (hΘ : ∀ A : Finset (TorusPoint m), P {ω | ∀ p ∈ A, p ∈ Θ ω} ≤ collectiveRate ^ A.card)
    (h0 : ∀ᵐ ω ∂P, ζ ω 0 = fun _ => true)
    (hstep : ∀ᵐ ω ∂P, ∀ (t : ℕ) (i : ZMod m × ZMod m),
      (t, i) ∉ Θ ω → necStepTorus m (ζ ω t) i = true → ζ ω (t + 1) i = true)
    (H : ℕ) : P {ω | ∃ t < H, majorityFailure (ζ ω (t+1)) ∨
        ∃ j : ZMod m, probeFailure (ζ ω (t+1)) (fun _ => j)} ≤
      ((H * m : ℕ) : ℝ≥0∞) * ENNReal.ofReal (199 / 200) ^ m +
      ((H + m) * (m * m) : ℕ) * ENNReal.ofReal (1/2) ^ m := by
  let U := fun p : Fin H × ZMod m =>
    packEvent Θ (probeCand p.1.val (fun _ => p.2)) m Finset.univ ∅
  calc
    _ ≤ P ((⋃ p, U p) ∪ torusBlockEvent Θ H) := by
      refine measure_mono_ae ?_
      filter_upwards [h0, hstep] with ω hω hs
      rintro ⟨t, ht, hf⟩
      obtain ⟨j, hj⟩ := hf.elim failure_has_row id
      exact or_iff_not_imp_right.mpr fun hb =>
        Set.mem_iUnion.mpr ⟨(⟨t, ht⟩, j), probeFailure_packs Θ ζ hm hω hs t _ hj
          (fun h => hb (torusBlockEvent_mono Θ ht.le h))⟩
    _ ≤ _ := by
      refine (measure_union_le _ _).trans (add_le_add ?_ (measure_separator_exp Θ P hm hΘ H))
      calc
        _ ≤ ∑' p, P (U p) := measure_iUnion_le U
        _ ≤ ∑' _p : Fin H × ZMod m, ENNReal.ofReal (199/200) ^ m :=
          tsum_le_tsum fun p => measure_probe_pack_le Θ P hΘ p.1.val (fun _ => p.2)
        _ = _ := by rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, ZMod.card, nsmul_eq_mul]

end Gacs
