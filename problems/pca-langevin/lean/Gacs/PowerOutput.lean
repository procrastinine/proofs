import Gacs.PowerWalk

/-!
# Uniform stability under large coherent operations

Each test of a north-east-centre update is assigned the operations that touch
its input or output in the wiring diagram. The required decay concerns sums
of gate norms at a single test. No bound on the total number of tests touched
by a gate is imposed.
-/

open Real Gacs.Toom

noncomputable section

namespace Gacs.Hybrid.Power

variable {Ω : Type*}

/-- All wrong outputs are covered by a small-walk event and the size groups
`[N B^j, N B^(j+1))`. -/
theorem bad_cover (r : RecordBound Pt Ω) {B N : ℕ} (hB : 2 ≤ B) (hN : 1 ≤ N)
    (t : ℕ) (x : ℤ × ℤ) (a : Ω)
    {η : History (ℤ × ℤ) Bool} (h₀ : ∀ y, η 0 y = true)
    (hsub : violSet necStep η ⊆ r.fails a) (ha : η (t+1) x = false) :
    a ∈ Dense r (t,x) (8*N) 1 ∨
      ∃ j, a ∈ Dense r (t,x) (length B N j) (N*B^j) := by
  classical
  obtain ⟨n, hn, U, hu, hU⟩ := nec_exists_violated_set h₀ ha
  obtain ⟨⟨T, hT, huT⟩, he⟩ := mem_Cand.mp hu
  have hp : n ≤ (T.filter fun u => u ∈ r.fails a).card := by
    rw [← he]
    exact Finset.card_le_card fun u h => Finset.mem_filter.mpr ⟨huT h, hsub (hU u h)⟩
  by_cases hh : n < N
  · exact Or.inl ⟨T, reach_mono (by omega) hT, hn.trans hp⟩
  right
  have hn' : 1 ≤ n / N := (Nat.le_div_iff_mul_le hN).mpr (by simp; omega)
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near hn' (by omega : 1 < B)
  have hlo : N*B^j ≤ n := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hN).mp hj
  have hhi : n < N*B^(j+1) := by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hN).mp hj'
  refine ⟨j, T, reach_mono ?_ hT, hlo.trans hp⟩
  unfold length
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

/-- Finite subadditivity and summation with a summable majorant. -/
def Aggregates (r : RecordBound Pt Ω) : Prop :=
  (∀ A B C : Set Ω, (∀ a ∈ A, a ∈ B ∨ a ∈ C) →
    r.amp A ∅ ∅ ≤ r.amp B ∅ ∅ + r.amp C ∅ ∅) ∧
  (∀ (f : ℕ → Set Ω) (g : ℕ → ℝ), Summable g →
    (∀ j, r.amp (f j) ∅ ∅ ≤ g j) → r.amp (⋃ j, f j) ∅ ∅ ≤ ∑' j, g j)

/-- Explicit amplitude estimate before choosing the noise level and separating size. -/
theorem record_estimate (r : RecordBound Pt Ω) (ag : Aggregates r) {B K N : ℕ} (hB : 2 ≤ B) (hK : 1 ≤ K) (hN : 1 ≤ N)
    {ε : ℝ} (hε : 0 ≤ ε) (hd : Decay r B ε)
    (hk : 16 * B * coeff B K ε * (B+1:ℝ) ≤ 1)
    (t : ℕ) (x : ℤ × ℤ) (E : Set Ω)
    (he : ∀ a ∈ E, ∃ η : History (ℤ × ℤ) Bool, (∀ y, η 0 y = true) ∧
      violSet necStep η ⊆ r.fails a ∧ η (t+1) x = false) :
    r.amp E ∅ ∅ ≤
      (24*N:ℝ)^3 * ε + (exp (-(N:ℝ)/2) * (1-exp (-(N:ℝ)/2))⁻¹ +
        ε * (24*N*B:ℝ)^3 * (1-(1:ℝ)/8)⁻¹) := by
  let a := exp (-(N:ℝ)/2)
  have ha : 0 ≤ a := (exp_pos _).le
  have ha' : a < 1 := by
    have : (1:ℝ) ≤ N := by exact_mod_cast hN
    exact exp_lt_one_iff.mpr (by linarith)
  let f := fun j => Dense r (t,x) (length B N j) (N*B^j)
  let A := Dense r (t,x) (8*N) 1
  have hj := ag.1 E A (⋃ j, f j) (by
    intro b hb
    obtain ⟨_, h₀, hsub, ha⟩ := he b hb
    exact (bad_cover r hB hN t x b h₀ hsub ha).imp_right Set.mem_iUnion.mpr)
  refine hj.trans (add_le_add ?_ ?_)
  · have h := dense_first _ hε hd (by omega : 1 ≤ 8*N) (t,x)
    rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, show (3:ℝ)*8 = 24 by norm_num] at h
    exact h
  · let c := ε * (24*N*B:ℝ)^3
    let g := fun j : ℕ => a*a^j + c*((1:ℝ)/8)^j
    have h₁ := (summable_geometric_of_lt_one ha ha').mul_left a
    have h₂ := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1:ℝ)/8)
      (by norm_num)).mul_left c
    refine (ag.2 f g (h₁.add h₂) ?_).trans_eq ?_
    · intro j
      have h := dense_le _ hB hK hN hε hd hk j (t,x)
      rw [pow_succ'] at h
      exact h
    · unfold g
      rw [h₁.tsum_add h₂, tsum_mul_left, tsum_mul_left,
        tsum_geometric_of_lt_one ha ha',
        tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1:ℝ)/8) (by norm_num)]

variable [Fintype Ω] [DecidableEq Ω]
  {w : Wiring (ℤ × ℤ) Bool Ω (fun _ => necStep)}
  (e : Experiment w (fun _ => true))

omit [DecidableEq Ω] in
theorem select_subadditive (v : Ket Ω) (A B C : Set Ω) (h : ∀ a ∈ A, a ∈ B ∨ a ∈ C) :
    ‖select A v‖ ≤ ‖select B v‖ + ‖select C v‖ := by
  let f : Bool → Set Ω := fun b => if b then B else C
  have ht : ∀ a ∈ A, ∃ b ∈ (Finset.univ : Finset Bool), a ∈ f b := by
    intro a ha
    rcases h a ha with hb | hc
    · exact ⟨true, Finset.mem_univ _, hb⟩
    · exact ⟨false, Finset.mem_univ _, hc⟩
  simpa [f, add_comm] using select_union_le v A _ f ht

omit [DecidableEq Ω] in
theorem select_count (v : Ket Ω) (f : ℕ → Set Ω) (g : ℕ → ℝ) (hg : Summable g)
    (h : ∀ j, ‖select (f j) v‖ ≤ g j) :
    ‖select (⋃ j, f j) v‖ ≤ ∑' j, g j := by
  classical
  let S := ⋃ j, f j
  have hS : ∀ a, ∃ j, a ∈ S → a ∈ f j := by
    intro a
    by_cases ht : a ∈ S
    · obtain ⟨j, h'⟩ := Set.mem_iUnion.mp ht
      exact ⟨j, fun _ => h'⟩
    · exact ⟨0, fun h => (ht h).elim⟩
  choose m hm using hS
  let J := Finset.univ.image m
  have hj : ∀ a ∈ S, ∃ j ∈ J, a ∈ f j :=
    fun a ha => ⟨m a, Finset.mem_image_of_mem _ (Finset.mem_univ _), hm a ha⟩
  exact (select_union_le v S J f hj).trans ((Finset.sum_le_sum (fun i _ => h i)).trans
    (hg.sum_le_tsum J (fun i _ => (norm_nonneg _).trans (h i))))

/-- Explicit amplitude estimate before choosing the noise level and separating size. -/
theorem output_bound {B K N : ℕ} (hB : 2 ≤ B) (hK : 1 ≤ K) (hN : 1 ≤ N)
    {ε : ℝ} (hε : 0 ≤ ε) (hd : Decay e.records B ε)
    (hk : 16 * B * coeff B K ε * (B+1:ℝ) ≤ 1)
    (t : ℕ) (x : ℤ × ℤ) (ht : w.active t x) :
    ‖select {a | w.record t x a = false} e.output‖ ≤
      (24*N:ℝ)^3 * ε + (exp (-(N:ℝ)/2) * (1-exp (-(N:ℝ)/2))⁻¹ +
        ε * (24*N*B:ℝ)^3 * (1-(1:ℝ)/8)⁻¹) := by
  refine record_estimate e.records ⟨select_subadditive e.output, select_count e.output⟩
    hB hK hN hε hd hk t x {a | w.record t x a = false} ?_
  intro a ha
  exact ⟨w.history (fun _ => true) a, fun _ => rfl, Set.Subset.rfl,
    (w.history_record _ _ ht).trans ha⟩

end Gacs.Hybrid.Power
