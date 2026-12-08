import EdgeSpin.WitnessChain

/-!
# Main theorems

* `EdgeSpin.selection_and_lower_bound` (A1) — in `EdgeSpin/LowerBound.lean`;
* `EdgeSpin.existence_at_bound` (A2);
* `EdgeSpin.no_degeneracy_irrational_or_zero` (A3) — in `EdgeSpin/LowerBound.lean`;
* corollaries `EdgeSpin.least_degree` and `EdgeSpin.resonance_iff_odd`;
* `EdgeSpin.K_eq_ceil`: the definition of `K` agrees with `max {q, ⌈(|p|+q)/2⌉}`.
-/

namespace EdgeSpin

open Finset Witness

lemma ceil_half (m : ℕ) : (m + 1) / 2 = ⌈(m : ℝ) / 2⌉₊ := by
  apply le_antisymm
  · have h := Nat.le_ceil ((m : ℝ) / 2)
    have h' : (m : ℝ) ≤ 2 * (⌈(m : ℝ) / 2⌉₊ : ℝ) := by linarith
    have h'' : m ≤ 2 * ⌈(m : ℝ) / 2⌉₊ := by exact_mod_cast h'
    omega
  · apply Nat.ceil_le.mpr
    have h : m ≤ 2 * ((m + 1) / 2) := by omega
    have h' : (m : ℝ) ≤ 2 * (((m + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h
    linarith

/-- `K p q = max {q, ⌈(|p| + q)/2⌉}` with the ceiling taken in `ℝ`. -/
theorem K_eq_ceil (p : ℤ) (q : ℕ) : K p q = max q ⌈(|(p : ℝ)| + q) / 2⌉₊ := by
  unfold K
  rw [ceil_half (p.natAbs + q)]
  congr 3
  push_cast
  rw [Nat.cast_natAbs, Int.cast_abs]

/-- The manuscript's buffer (on the touched set `A`) implies the one used here (on `F`). -/
theorem isLocalLeftEdgeReversal_of_touched {L : ℕ} {α : ℕ → ℕ}
    (h : IsLocalLeftEdgeReversalTouched L α) : IsLocalLeftEdgeReversal L α :=
  ⟨h.1, fun i hi => h.2 i (netFlips_subset_touched L α hi)⟩

/-- For a process with every `α_i ∈ {0, 1}` (as in (A2)) the two buffer conventions agree. -/
theorem touchedBuffer_of_01 {L : ℕ} {α : ℕ → ℕ} (h01 : ∀ i, α i = 0 ∨ α i = 1)
    (h : IsLocalLeftEdgeReversal L α) : IsLocalLeftEdgeReversalTouched L α := by
  refine ⟨h.1, fun i hi => h.2 i ?_⟩
  obtain ⟨hi1, hi2⟩ := mem_touched.mp hi
  refine mem_netFlips.mpr ⟨hi1, ?_⟩
  rcases h01 i with h0 | h0
  · omega
  · rw [h0]; exact odd_one

lemma touched_eq_netFlips_of_01 {L : ℕ} {α : ℕ → ℕ} (h01 : ∀ i, α i = 0 ∨ α i = 1) :
    touched L α = netFlips L α := by
  ext i
  rw [mem_touched, mem_netFlips]
  rcases h01 i with h | h <;> simp [h]

lemma degree_eq_card_of_01 {L : ℕ} {α : ℕ → ℕ} (h01 : ∀ i, α i = 0 ∨ α i = 1) :
    degree L α = (netFlips L α).card := by
  unfold degree netFlips
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases h01 i with h | h <;> simp [h]

/-- **(A2) Existence at the bound.**  If `p` is odd (and `J₂/J = p/q`, `q > 0`), then for every
chain length `L ≥ 2K + 1` there are a classical configuration `s` and a connected local
left-edge reversal `α` with every `α_i ∈ {0, 1}` and degree exactly `K`, such that `s` and
`s^F` have equal energy.  Moreover every net flip is `≤ 2K - 1` and no three net flips lie
within three consecutive sites.  (Coprimality of `p, q` is not needed here.) -/
theorem existence_at_bound (J J₂ : ℝ) (hJ : J ≠ 0) (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hratio : J₂ / J = p / q) (hp : Odd p) (L : ℕ) (hL : 2 * K p q + 1 ≤ L) :
    ∃ (s : ℕ → ℤ) (α : ℕ → ℕ), IsSpinConfig L s ∧ (∀ i, α i = 0 ∨ α i = 1) ∧
      IsConnected L α ∧ IsLocalLeftEdgeReversal L α ∧ degree L α = K p q ∧
      (∀ i ∈ netFlips L α, i ≤ 2 * K p q - 1) ∧
      (∀ i ∈ netFlips L α, ∀ j ∈ netFlips L α, ∀ k ∈ netFlips L α,
        i < j → j < k → i + 3 ≤ k) ∧
      energy J J₂ L (flipAt (netFlips L α) s) = energy J J₂ L s := by
  obtain ⟨B, r, hs, h1, h2, hK⟩ := exists_blocks p q hq hp
  have hwl' := wlen_eq (B :: r)
  have hwl : wlen (B :: r) + 1 ≤ L := by omega
  refine ⟨spinsOf (B :: r), alphaOf (B :: r), witness_isSpinConfig B r hs L,
    witness_alpha01 B r, witness_connected B r L, witness_local B r L hwl,
    by rw [witness_degree B r L hwl, hK], ?_, ?_, ?_⟩
  · intro i hi
    have := lt_wlen_of_wf _ _ (mem_netFlips_alphaOf.mp hi).2
    omega
  · intro i hi j hj k hk hij hjk
    by_contra hlt
    have hj' : j = i + 1 := by omega
    have hk' : k = i + 2 := by omega
    subst hj' hk'
    have := wf_no_three (B :: r) i (mem_netFlips_alphaOf.mp hi).2 (mem_netFlips_alphaOf.mp hj).2
    rw [(mem_netFlips_alphaOf.mp hk).2] at this
    exact Bool.noConfusion this
  have e := energy_flip_sub J J₂ L (netFlips L (alphaOf (B :: r))) (spinsOf (B :: r))
  rw [witness_bond1 B r hs L hwl, witness_bond2 B r hs L hwl] at e
  have hX1 : ((2 * sumY (B :: r) - B.y : ℤ) : ℝ) = p := by exact_mod_cast h1
  have hX2 : ((-2 * (numD (B :: r) : ℤ) - 1 + (if B.dbl then 1 else 0) : ℤ) : ℝ) = -(q : ℝ) := by
    have : (-2 * (numD (B :: r) : ℤ) - 1 + (if B.dbl then 1 else 0) : ℤ) = -(q : ℤ) := by
      split_ifs at h2 ⊢ <;> omega
    exact_mod_cast this
  rw [hX1, hX2] at e
  have hJ2 : J₂ * q = J * p := by
    field_simp at hratio
    linarith
  linarith

/-- **Theorem A(c) of the manuscript.**  For odd `p` and every `L ≥ 2K + 1` there are a configuration `s`
and a set of sites `F = {v₁ < ⋯ < v_K}` with `v₁ = 1` and `v_K ≤ 2K - 1` such that
`E(s^F) = E(s)` and the subgraph of the chain's interaction graph (bonds of length 1 and 2)
induced on `F` is the path `v₁ - v₂ - ⋯ - v_K`: two elements `i < j` of `F` are joined by a
bond (`j - i ≤ 2`) exactly when they are consecutive in `F`. -/
theorem witness_induced_path (J J₂ : ℝ) (hJ : J ≠ 0) (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hratio : J₂ / J = p / q) (hp : Odd p) (L : ℕ) (hL : 2 * K p q + 1 ≤ L) :
    ∃ (s : ℕ → ℤ) (F : Finset ℕ), IsSpinConfig L s ∧ F ⊆ Icc 1 L ∧ 1 ∈ F ∧
      F.card = K p q ∧ (∀ v ∈ F, v ≤ 2 * K p q - 1) ∧
      (∀ i ∈ F, ∀ j ∈ F, i < j → (j ≤ i + 2 ↔ ∀ k ∈ F, ¬ (i < k ∧ k < j))) ∧
      energy J J₂ L (flipAt F s) = energy J J₂ L s := by
  obtain ⟨s, α, hs, h01, hconn, hloc, hdeg, hmax, hthree, heq⟩ :=
    existence_at_bound J J₂ hJ p q hq hratio hp L hL
  have hAF := touched_eq_netFlips_of_01 (L := L) h01
  refine ⟨s, netFlips L α, hs, Finset.filter_subset _ _, hloc.1,
    by rw [← degree_eq_card_of_01 h01, hdeg], hmax, ?_, heq⟩
  intro i hi j hj hij
  constructor
  · rintro hji k hk ⟨hik, hkj⟩
    have := hthree i hi k hk j hj hik hkj
    omega
  · intro hbetween
    rw [← hAF] at hi hj hbetween
    exact hconn i hi j hj hij hbetween

/-- **Theorem A(b) of the manuscript.**  With the paper's buffer `max supp α ≤ L - 2`: if `α` has
connected support, `1 ∈ F(α)`, and `E(s^{F(α)}) = E(s)` for some `s`, then `|α| ≥ K`
(and `p` is odd). -/
theorem order_bound (J J₂ : ℝ) (hJ : J ≠ 0) (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Nat.gcd p.natAbs q = 1) (hratio : J₂ / J = p / q)
    (L : ℕ) (s : ℕ → ℤ) (hs : IsSpinConfig L s) (α : ℕ → ℕ)
    (hconn : IsConnected L α) (hloc : IsLocalLeftEdgeReversalTouched L α)
    (heq : energy J J₂ L (flipAt (netFlips L α) s) = energy J J₂ L s) :
    Odd p ∧ K p q ≤ degree L α :=
  selection_and_lower_bound J J₂ hJ p q hq hpq hratio L s hs α hconn
    (isLocalLeftEdgeReversal_of_touched hloc) heq

/-- **Least degree.**  For `J₂/J = p/q` in lowest terms with `p` odd and `L ≥ 2K + 1`, the least
degree of a connected local left-edge reversal between two classical configurations of equal
energy is exactly `K`. -/
theorem least_degree (J J₂ : ℝ) (hJ : J ≠ 0) (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Nat.gcd p.natAbs q = 1) (hratio : J₂ / J = p / q) (hp : Odd p)
    (L : ℕ) (hL : 2 * K p q + 1 ≤ L) :
    IsLeast {n : ℕ | ∃ (s : ℕ → ℤ) (α : ℕ → ℕ), IsSpinConfig L s ∧ IsConnected L α ∧
      IsLocalLeftEdgeReversal L α ∧ degree L α = n ∧
      energy J J₂ L (flipAt (netFlips L α) s) = energy J J₂ L s} (K p q) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨s, α, hs, -, hc, hl, hn, -, -, he⟩ :=
      existence_at_bound J J₂ hJ p q hq hratio hp L hL
    exact ⟨s, α, hs, hc, hl, hn, he⟩
  · rintro n ⟨s, α, hs, hc, hl, rfl, he⟩
    exact (selection_and_lower_bound J J₂ hJ p q hq hpq hratio L s hs α hc hl he).2

/-- **Selection rule.**  For `J₂/J = p/q` in lowest terms and `L ≥ 2K + 1`, a connected local
left-edge reversal between two classical configurations of equal energy exists if and only if
`p` is odd. -/
theorem resonance_iff_odd (J J₂ : ℝ) (hJ : J ≠ 0) (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Nat.gcd p.natAbs q = 1) (hratio : J₂ / J = p / q)
    (L : ℕ) (hL : 2 * K p q + 1 ≤ L) :
    (∃ (s : ℕ → ℤ) (α : ℕ → ℕ), IsSpinConfig L s ∧ IsConnected L α ∧
      IsLocalLeftEdgeReversal L α ∧
      energy J J₂ L (flipAt (netFlips L α) s) = energy J J₂ L s) ↔ Odd p := by
  constructor
  · rintro ⟨s, α, hs, hc, hl, he⟩
    exact (selection_and_lower_bound J J₂ hJ p q hq hpq hratio L s hs α hc hl he).1
  · intro hp
    obtain ⟨s, α, hs, -, hc, hl, -, -, -, he⟩ :=
      existence_at_bound J J₂ hJ p q hq hratio hp L hL
    exact ⟨s, α, hs, hc, hl, he⟩

end EdgeSpin
