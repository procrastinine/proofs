import EdgeSpin.BondChange

/-!
# The cost of a connected flip: `C₂ ≤ n` and `C₁ + C₂ ≤ 2n`

Instead of the run decomposition of the manuscript (`C₁ = 2h-1`, `C₂ = 2(t+z)+1-u`,
`n ≥ h+t+2z`), we prove the two inequalities directly by a left-to-right scan of the chain
(a finite transfer automaton).  The state after site `j` is
`(f_{j-1}, f_j, a_{j-1}, a_j)` with `f_i = [i ∈ F]`, `a_i = [i ∈ A]`.  Each site costs
`w_i = 1` if `i ∈ F`, `2` if `i ∈ A \ F`, `0` otherwise (a lower bound for `α_i`).
Going from site `j` to `j+1` completes the bonds `(j, j+1)` and `(j-1, j+1)`.
The potentials `phi1`, `phi2` below are lower bounds for
`W - C₂` and `2W - C₁ - C₂` over all admissible prefixes ending in a given state; the step
inequalities and the base case are finite checks (`decide`), and all potentials are `≥ 0`.
Connectivity enters only through: two consecutive untouched sites are followed by an
untouched site.  No right-end buffer is needed for these two inequalities.
-/

namespace EdgeSpin

open Finset

/-- Lower bound for the number of visits of a site. -/
def wB (f a : Bool) : ℤ := if f then 1 else if a then 2 else 0

/-- Cut indicator. -/
def cB (x y : Bool) : ℤ := if x = y then 0 else 1

/-- Potential for `W - C₂`, indexed by `(f_{j-1}, f_j, a_{j-1}, a_j)`. -/
def phi1 : Bool → Bool → Bool → Bool → ℤ
  | false, false, false, false => 0
  | false, false, false, true => 2
  | false, false, true, false => 2
  | false, false, true, true => 4
  | false, true, false, true => 2
  | false, true, true, true => 2
  | true, false, true, false => 1
  | true, false, true, true => 3
  | true, true, true, true => 2
  | _, _, _, _ => 0

/-- Potential for `2W - C₁ - C₂`, indexed by `(f_{j-1}, f_j, a_{j-1}, a_j)`. -/
def phi2 : Bool → Bool → Bool → Bool → ℤ
  | false, false, false, false => 0
  | false, false, false, true => 4
  | false, false, true, false => 4
  | false, false, true, true => 8
  | false, true, false, true => 2
  | false, true, true, true => 4
  | true, false, true, false => 1
  | true, false, true, true => 5
  | true, true, true, true => 3
  | _, _, _, _ => 0

lemma phi_nonneg : ∀ x y z w : Bool, 0 ≤ phi1 x y z w ∧ 0 ≤ phi2 x y z w := by decide

/-- Base case: the state after sites `1, 2`, with `1 ∈ F`. -/
lemma phi_base : ∀ f2 a2 : Bool, (f2 = true → a2 = true) →
    phi1 true f2 true a2 ≤ wB true true + wB f2 a2 ∧
    phi2 true f2 true a2 ≤ 2 * (wB true true + wB f2 a2) - cB true f2 := by decide

/-- One step of the scan. -/
lemma phi_step : ∀ f0 f1 f2 a0 a1 a2 : Bool,
    (f0 = true → a0 = true) → (f1 = true → a1 = true) → (f2 = true → a2 = true) →
    (a0 = false → a1 = false → a2 = false) →
    phi1 f1 f2 a1 a2 ≤ phi1 f0 f1 a0 a1 + wB f2 a2 - cB f0 f2 ∧
    phi2 f1 f2 a1 a2 ≤ phi2 f0 f1 a0 a1 + 2 * wB f2 a2 - cB f1 f2 - cB f0 f2 := by decide

/-- The scan, for Boolean words `f ≤ a` on sites `1, …, L` with `f 1 = true` and the local
connectivity property. -/
theorem scan_bound (L : ℕ) (f a : ℕ → Bool) (hfa : ∀ i, f i = true → a i = true)
    (h1 : f 1 = true)
    (hc : ∀ i, 1 ≤ i → i + 2 ≤ L → a i = false → a (i + 1) = false → a (i + 2) = false)
    (hL : 2 ≤ L) :
    ∑ i ∈ range (L - 2), cB (f (i + 1)) (f (i + 3)) ≤ ∑ i ∈ range L, wB (f (i + 1)) (a (i + 1)) ∧
    ∑ i ∈ range (L - 1), cB (f (i + 1)) (f (i + 2)) +
        ∑ i ∈ range (L - 2), cB (f (i + 1)) (f (i + 3)) ≤
      2 * ∑ i ∈ range L, wB (f (i + 1)) (a (i + 1)) := by
  have key : ∀ k, k + 2 ≤ L →
      phi1 (f (k + 1)) (f (k + 2)) (a (k + 1)) (a (k + 2)) ≤
          ∑ i ∈ range (k + 2), wB (f (i + 1)) (a (i + 1)) -
            ∑ i ∈ range k, cB (f (i + 1)) (f (i + 3)) ∧
      phi2 (f (k + 1)) (f (k + 2)) (a (k + 1)) (a (k + 2)) ≤
          2 * ∑ i ∈ range (k + 2), wB (f (i + 1)) (a (i + 1)) -
            ∑ i ∈ range (k + 1), cB (f (i + 1)) (f (i + 2)) -
            ∑ i ∈ range k, cB (f (i + 1)) (f (i + 3)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hb := phi_base (f 2) (a 2) (hfa 2)
      have ha1 : a 1 = true := hfa 1 h1
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, h1, ha1] at hb ⊢
      constructor <;> linarith [hb.1, hb.2]
    | succ k ih =>
      intro hk
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hs := phi_step (f (k + 1)) (f (k + 2)) (f (k + 3)) (a (k + 1)) (a (k + 2)) (a (k + 3))
        (hfa _) (hfa _) (hfa _) (hc (k + 1) (by omega) (by omega))
      have e1 : k + 1 + 2 = k + 2 + 1 := by omega
      rw [e1, Finset.sum_range_succ (fun i => wB (f (i + 1)) (a (i + 1))) (k + 2),
        Finset.sum_range_succ (fun i => cB (f (i + 1)) (f (i + 2))) (k + 1),
        Finset.sum_range_succ (fun i => cB (f (i + 1)) (f (i + 3))) k]
      have e2 : k + 2 + 1 = k + 3 := by omega
      have e3 : k + 1 + 1 = k + 2 := by omega
      simp only [e2, e3]
      constructor <;> linarith [hs.1, hs.2]
  obtain ⟨k1, k2⟩ := key (L - 2) (by omega)
  have e4 : L - 2 + 2 = L := by omega
  have e5 : L - 2 + 1 = L - 1 := by omega
  rw [e4, e5] at k1 k2
  have hn := phi_nonneg (f (L - 1)) (f L) (a (L - 1)) (a L)
  constructor <;> linarith [hn.1, hn.2]

/-- Connectivity implies: two consecutive untouched sites to the right of site `1 ∈ A` are
followed by an untouched site. -/
lemma local_conn {L : ℕ} {α : ℕ → ℕ} (hconn : IsConnected L α) (h1 : 1 ∈ touched L α)
    (i : ℕ) (hi : 1 ≤ i) (hiL : i + 2 ≤ L) (h0 : i ∉ touched L α)
    (h0' : i + 1 ∉ touched L α) : i + 2 ∉ touched L α := by
  intro h2
  have hi1 : 1 < i := by
    rcases Nat.eq_or_lt_of_le hi with h | h
    · subst h; exact absurd h1 h0
    · exact h
  set S := (touched L α).filter (· < i) with hSdef
  have hS : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨h1, hi1⟩⟩
  have hkS : S.max' hS ∈ S := S.max'_mem hS
  rw [Finset.mem_filter] at hkS
  have hle := hconn (S.max' hS) hkS.1 (i + 2) h2 (by omega) (by
    rintro m hm ⟨hkm, hmi⟩
    by_cases hmi' : m < i
    · have := S.le_max' m (Finset.mem_filter.mpr ⟨hm, hmi'⟩)
      omega
    · have : m = i ∨ m = i + 1 := by omega
      rcases this with rfl | rfl
      · exact h0 hm
      · exact h0' hm)
  omega

lemma mem_netFlips {L : ℕ} {α : ℕ → ℕ} {i : ℕ} :
    i ∈ netFlips L α ↔ i ∈ Icc 1 L ∧ Odd (α i) := by
  simp [netFlips]

lemma mem_touched {L : ℕ} {α : ℕ → ℕ} {i : ℕ} :
    i ∈ touched L α ↔ i ∈ Icc 1 L ∧ 0 < α i := by
  simp [touched]

lemma netFlips_subset_touched (L : ℕ) (α : ℕ → ℕ) : netFlips L α ⊆ touched L α := by
  intro i hi
  rw [mem_netFlips] at hi
  rw [mem_touched]
  exact ⟨hi.1, hi.2.pos⟩

lemma cutZ_eq_sum (L d : ℕ) (F : Finset ℕ) :
    cutZ L d F = ∑ i ∈ range (L - d), cB (decide (i + 1 ∈ F)) (decide (i + 1 + d ∈ F)) := by
  unfold cutZ
  rw [sum_Icc_one_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : i + 1 ∈ F <;> by_cases h2 : i + 1 + d ∈ F <;> simp [h1, h2, cB]

lemma wB_le_alpha {L : ℕ} {α : ℕ → ℕ} {i : ℕ} (hi : i ∈ Icc 1 L) :
    wB (decide (i ∈ netFlips L α)) (decide (i ∈ touched L α)) ≤ (α i : ℤ) := by
  unfold wB
  by_cases hF : i ∈ netFlips L α
  · rw [mem_netFlips] at hF
    simp only [mem_netFlips, hF, and_self, decide_true, ite_true]
    have := hF.2.pos
    omega
  · by_cases hA : i ∈ touched L α
    · have hA' := (mem_touched.mp hA).2
      have hF' : ¬ Odd (α i) := fun h => hF (mem_netFlips.mpr ⟨hi, h⟩)
      rw [Nat.not_odd_iff_even] at hF'
      obtain ⟨r, hr⟩ := hF'
      simp only [hF, hA, decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true]
      omega
    · simp only [hF, hA, decide_false, Bool.false_eq_true, ite_false]
      positivity

/-- **The cost of a connected flip.** For a connected process with `1 ∈ F`:
`C₂ ≤ n` and `C₁ + C₂ ≤ 2n`. -/
theorem cut_bounds {L : ℕ} {α : ℕ → ℕ} (hconn : IsConnected L α) (h1 : 1 ∈ netFlips L α) :
    cutZ L 2 (netFlips L α) ≤ (degree L α : ℤ) ∧
      cutZ L 1 (netFlips L α) + cutZ L 2 (netFlips L α) ≤ 2 * (degree L α : ℤ) := by
  have hL1 : 1 ≤ L := by
    have := (mem_netFlips.mp h1).1
    rw [Finset.mem_Icc] at this
    omega
  have hdeg : ∑ i ∈ range L, wB (decide (i + 1 ∈ netFlips L α)) (decide (i + 1 ∈ touched L α))
      ≤ (degree L α : ℤ) := by
    unfold degree
    rw [sum_Icc_one_eq_sum_range]
    push_cast
    refine Finset.sum_le_sum fun i hi => wB_le_alpha ?_
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc]
    omega
  rcases Nat.lt_or_ge L 2 with hL2 | hL2
  · have hL : L = 1 := by omega
    subst hL
    simp only [cutZ, Nat.sub_self, Nat.reduceSub] at hdeg ⊢
    have : (0 : ℤ) ≤ (degree 1 α : ℤ) := by positivity
    simp
  have hs := scan_bound L (fun i => decide (i ∈ netFlips L α)) (fun i => decide (i ∈ touched L α))
    (fun i h => by simpa using netFlips_subset_touched L α (by simpa using h))
    (by simpa using h1)
    (fun i hi hiL h0 h0' => by
      have := local_conn hconn (netFlips_subset_touched L α h1) i hi hiL
        (by simpa using h0) (by simpa using h0')
      simpa using this)
    hL2
  rw [cutZ_eq_sum, cutZ_eq_sum]
  constructor <;> linarith [hs.1, hs.2]

end EdgeSpin
