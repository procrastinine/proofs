import EdgeSpin.Witness

/-!
# The witness on the chain `1, …, L`

From a block list `l` we build the process `alphaOf l` (each site flipped once if it is a net
flip of the word, never otherwise) and the spins `spinsOf l` (`s_{i+1} = s_i b_i`).  We compute
its degree and both bond changes, and we choose the block list for given odd `p` and `q > 0`.
-/

namespace EdgeSpin

namespace Witness

open Finset

/-- Spins from bond variables: `s_0 = 1`, `s_{i+1} = s_i b_i`. -/
def spinOf (b : ℕ → ℤ) : ℕ → ℤ
  | 0 => 1
  | i + 1 => spinOf b i * b i

lemma spinOf_pm {b : ℕ → ℤ} (hb : ∀ i, b i = 1 ∨ b i = -1) :
    ∀ i, spinOf b i = 1 ∨ spinOf b i = -1
  | 0 => Or.inl rfl
  | i + 1 => by
    rcases spinOf_pm hb i with h | h <;> rcases hb i with h' | h' <;> simp [spinOf, h, h']

lemma spinOf_sq {b : ℕ → ℤ} (hb : ∀ i, b i = 1 ∨ b i = -1) (i : ℕ) :
    spinOf b i * spinOf b i = 1 := by
  rcases spinOf_pm hb i with h | h <;> simp [h]

lemma spinOf_mul_one {b : ℕ → ℤ} (hb : ∀ i, b i = 1 ∨ b i = -1) (i : ℕ) :
    spinOf b i * spinOf b (i + 1) = b i := by
  have := spinOf_sq hb i
  simp only [spinOf]
  linear_combination (b i) * this

lemma spinOf_mul_two {b : ℕ → ℤ} (hb : ∀ i, b i = 1 ∨ b i = -1) (i : ℕ) :
    spinOf b i * spinOf b (i + 2) = b i * b (i + 1) := by
  have := spinOf_sq hb i
  simp only [spinOf]
  linear_combination (b i * b (i + 1)) * this

lemma wb_pm {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    ∀ l : List Block, Signs l → ∀ i, wb σ l i = 1 ∨ wb σ l i = -1
  | [], _, i => by
    unfold wb
    split_ifs
    · exact hσ
    · exact Or.inl rfl
  | B :: r, hs, i => by
    have hy := hs B List.mem_cons_self
    unfold wb
    split_ifs
    · rcases hy with h | h <;> simp [h]
    · exact hy
    · exact wb_pm hσ r (fun B' hB' => hs B' (List.mem_cons_of_mem _ hB')) _

lemma lastY_pm : ∀ l : List Block, Signs l → l ≠ [] → lastY l = 1 ∨ lastY l = -1
  | [], _, h => absurd rfl h
  | [B], hs, _ => hs B List.mem_cons_self
  | _ :: B' :: r, hs, _ => by
    simp only [lastY]
    exact lastY_pm (B' :: r) (fun B'' h => hs B'' (List.mem_cons_of_mem _ h))
      (List.cons_ne_nil _ _)

/-- The witness process: `α_i = 1` on the net flips of the word, `0` elsewhere. -/
def alphaOf (l : List Block) : ℕ → ℕ := fun i => if wf l i then 1 else 0

/-- Sign of the bond after the last run. -/
def sigmaOf (l : List Block) : ℤ := -lastY l

/-- The witness spins. -/
def spinsOf (l : List Block) : ℕ → ℤ := spinOf (wb (sigmaOf l) l)

lemma mem_netFlips_alphaOf {L : ℕ} {l : List Block} {i : ℕ} :
    i ∈ netFlips L (alphaOf l) ↔ i ∈ Icc 1 L ∧ wf l i = true := by
  rw [mem_netFlips]
  unfold alphaOf
  by_cases h : wf l i <;> simp [h]

lemma mem_touched_alphaOf {L : ℕ} {l : List Block} {i : ℕ} :
    i ∈ touched L (alphaOf l) ↔ i ∈ Icc 1 L ∧ wf l i = true := by
  rw [mem_touched]
  unfold alphaOf
  by_cases h : wf l i <;> simp [h]

section chain

variable (B : Block) (r : List Block) (hs : Signs (B :: r)) (L : ℕ)
  (hL : wlen (B :: r) + 1 ≤ L)
include hs

lemma wb_sigma_pm : ∀ i, wb (sigmaOf (B :: r)) (B :: r) i = 1 ∨
    wb (sigmaOf (B :: r)) (B :: r) i = -1 := by
  apply wb_pm _ _ hs
  rcases lastY_pm (B :: r) hs (List.cons_ne_nil _ _) with h | h <;> simp [sigmaOf, h]

lemma witness_isSpinConfig : IsSpinConfig L (spinsOf (B :: r)) :=
  fun i _ => spinOf_pm (wb_sigma_pm B r hs) i

omit hs in
lemma witness_alpha01 : ∀ i, alphaOf (B :: r) i = 0 ∨ alphaOf (B :: r) i = 1 := by
  intro i
  unfold alphaOf
  split_ifs <;> simp

omit hs in
lemma witness_connected : IsConnected L (alphaOf (B :: r)) := by
  intro i hi j hj hij hbetween
  by_contra hlt
  push Not at hlt
  have hi' := mem_touched_alphaOf.mp hi
  have hj' := mem_touched_alphaOf.mp hj
  rw [Finset.mem_Icc] at hi' hj'
  have hnot : ∀ m, i < m → m < j → wf (B :: r) m = false := by
    intro m h1 h2
    by_contra hm
    rw [Bool.not_eq_false] at hm
    exact hbetween m (mem_touched_alphaOf.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hm⟩)
      ⟨h1, h2⟩
  have := wf_gap (B :: r) (i + 1) (hnot _ (by omega) (by omega)) (hnot _ (by omega) (by omega))
    j (by omega)
  rw [this] at hj'
  exact Bool.noConfusion hj'.2

omit hs in
include hL in
lemma witness_local : IsLocalLeftEdgeReversal L (alphaOf (B :: r)) := by
  refine ⟨mem_netFlips_alphaOf.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, wf_cons_one B r⟩, ?_⟩
  intro i hi
  have := lt_wlen_of_wf _ _ (mem_netFlips_alphaOf.mp hi).2
  omega

omit hs in
include hL in
lemma witness_degree : degree L (alphaOf (B :: r)) = (B :: r).length + numD (B :: r) := by
  unfold degree
  rw [sum_Icc_one_eq_sum_range, ← sum_cnt (B :: r) (L + 1) (by omega), Finset.sum_range_succ']
  have h0 : cntTerm (B :: r) 0 = 0 := by simp [cntTerm, wf_zero]
  rw [h0, add_zero]
  rfl

omit hs in
/-- Translating a cut-bond term of the chain into the word. -/
lemma term_eq {d i : ℕ} (hi : i ∈ Icc 1 (L - d)) :
    (if (i ∈ netFlips L (alphaOf (B :: r)) ↔ i + d ∈ netFlips L (alphaOf (B :: r))) then 0
      else spinsOf (B :: r) i * spinsOf (B :: r) (i + d)) =
    if wf (B :: r) i = wf (B :: r) (i + d) then 0
      else spinsOf (B :: r) i * spinsOf (B :: r) (i + d) := by
  rw [Finset.mem_Icc] at hi
  have e1 : i ∈ netFlips L (alphaOf (B :: r)) ↔ wf (B :: r) i = true := by
    rw [mem_netFlips_alphaOf, Finset.mem_Icc]; constructor
    · exact fun h => h.2
    · exact fun h => ⟨⟨by omega, by omega⟩, h⟩
  have e2 : i + d ∈ netFlips L (alphaOf (B :: r)) ↔ wf (B :: r) (i + d) = true := by
    rw [mem_netFlips_alphaOf, Finset.mem_Icc]; constructor
    · exact fun h => h.2
    · exact fun h => ⟨⟨by omega, by omega⟩, h⟩
  by_cases h1 : wf (B :: r) i = true <;> by_cases h2 : wf (B :: r) (i + d) = true <;>
    simp [e1, e2, h1, h2]

include hL in
lemma witness_bond1 :
    bondChange L 1 (netFlips L (alphaOf (B :: r))) (spinsOf (B :: r)) =
      2 * sumY (B :: r) - B.y := by
  have hb := wb_sigma_pm B r hs
  unfold bondChange
  rw [Finset.sum_congr rfl (fun i hi => term_eq B r L hi)]
  have : ∀ i, (if wf (B :: r) i = wf (B :: r) (i + 1) then (0 : ℤ)
      else spinsOf (B :: r) i * spinsOf (B :: r) (i + 1)) = nnTerm (sigmaOf (B :: r)) (B :: r) i := by
    intro i
    unfold nnTerm spinsOf
    rw [spinOf_mul_one hb]
  simp only [this]
  rw [sum_Icc_one_eq_sum_range]
  have hsum := sum_nn (sigmaOf (B :: r)) (B :: r) L (by omega)
  rw [show L = L - 1 + 1 by omega, Finset.sum_range_succ'] at hsum
  have h0 : nnTerm (sigmaOf (B :: r)) (B :: r) 0 = B.y := by
    unfold nnTerm
    rw [wf_zero, wf_cons_one, wb_cons_lt (by unfold Block.len; split_ifs <;> omega)]
    simp
  rw [h0] at hsum
  linarith

include hL in
lemma witness_bond2 :
    bondChange L 2 (netFlips L (alphaOf (B :: r))) (spinsOf (B :: r)) =
      -2 * (numD (B :: r) : ℤ) - 1 + (if B.dbl then 1 else 0) := by
  have hb := wb_sigma_pm B r hs
  have hy : B.y = 1 ∨ B.y = -1 := hs B List.mem_cons_self
  unfold bondChange
  rw [Finset.sum_congr rfl (fun i hi => term_eq B r L hi)]
  have : ∀ i, (if wf (B :: r) i = wf (B :: r) (i + 2) then (0 : ℤ)
      else spinsOf (B :: r) i * spinsOf (B :: r) (i + 2)) =
        nnnTerm (sigmaOf (B :: r)) (B :: r) i := by
    intro i
    unfold nnnTerm spinsOf
    rw [spinOf_mul_two hb]
  simp only [this]
  rw [sum_Icc_one_eq_sum_range]
  have hL2 : 2 ≤ L := by
    have := wlen_eq (B :: r)
    simp only [List.length_cons] at this
    omega
  have hsum := sum_nnn (sigmaOf (B :: r)) (B :: r) hs (L - 1) (by omega)
  rw [show L - 1 = L - 2 + 1 by omega, Finset.sum_range_succ'] at hsum
  have hlast : lastY (B :: r) * sigmaOf (B :: r) = -1 := by
    rcases lastY_pm (B :: r) hs (List.cons_ne_nil _ _) with h | h <;> simp [sigmaOf, h]
  have h0 : nnnTerm (sigmaOf (B :: r)) (B :: r) 0 = -(if B.dbl then 1 else 0) := by
    rcases B with ⟨d, y⟩
    simp only at hy
    cases d
    · obtain ⟨e0, -, e2, -⟩ := vals_S (sigmaOf (⟨false, y⟩ :: r)) y r
      simp [nnnTerm, e0, e2]
    · obtain ⟨e0, -, e2, -, -, w0, w1, -⟩ := vals_D (sigmaOf (⟨true, y⟩ :: r)) y r
      simp only [nnnTerm, e0, e2, w0, w1]
      rcases hy with rfl | rfl <;> simp
  rw [h0, hlast] at hsum
  linarith

end chain

/-- Choice of the per-block data (the tail after the first block). -/
lemma exists_tail : ∀ (m t : ℕ) (r : ℤ), t ≤ m → -(m : ℤ) ≤ r → r ≤ m → (r + m) % 2 = 0 →
    ∃ tl : List Block, tl.length = m ∧ Signs tl ∧ sumY tl = r ∧ numD tl = t
  | 0, t, r, ht, h1, h2, _ =>
    ⟨[], rfl, by simp [Signs], by simp [sumY]; omega, by simp [numD]; omega⟩
  | m + 1, t, r, ht, h1, h2, hpar => by
    push_cast at h1 h2 hpar
    by_cases hr : 0 < r
    · obtain ⟨tl, hlen, hs, hsum, hd⟩ :=
        exists_tail m (t - 1) (r - 1) (by omega) (by omega) (by omega) (by omega)
      refine ⟨⟨decide (0 < t), 1⟩ :: tl, by simp [hlen], ?_, by simp [sumY, hsum], ?_⟩
      · intro B hB
        rcases List.mem_cons.mp hB with rfl | hB
        · exact Or.inl rfl
        · exact hs B hB
      · simp only [numD, hd, decide_eq_true_eq]
        split_ifs <;> omega
    · obtain ⟨tl, hlen, hs, hsum, hd⟩ :=
        exists_tail m (t - 1) (r + 1) (by omega) (by omega) (by omega) (by omega)
      refine ⟨⟨decide (0 < t), -1⟩ :: tl, by simp [hlen], ?_, by simp [sumY, hsum], ?_⟩
      · intro B hB
        rcases List.mem_cons.mp hB with rfl | hB
        · exact Or.inr rfl
        · exact hs B hB
      · simp only [numD, hd, decide_eq_true_eq]
        split_ifs <;> omega

/-- For odd `p` and `q > 0`: a block list with `Δn₁ = p`, `Δn₂ = -q` and `h + #D = K`. -/
lemma exists_blocks (p : ℤ) (q : ℕ) (hq : 0 < q) (hp : Odd p) :
    ∃ (B : Block) (r : List Block), Signs (B :: r) ∧ 2 * sumY (B :: r) - B.y = p ∧
      2 * numD (B :: r) + 1 = q + (if B.dbl then 1 else 0) ∧
      (B :: r).length + numD (B :: r) = K p q := by
  obtain ⟨k, hk⟩ := hp
  have hpa : ((p.natAbs : ℕ) : ℤ) = |p| := Int.natCast_natAbs p
  have hp1 := le_abs_self p
  have hp2 := neg_abs_le p
  have hodd : p.natAbs % 2 = 1 := by omega
  set pa := p.natAbs with hpadef
  set h := max ((pa + 1) / 2) ((q + 1) / 2) with hh
  have hh1 : (pa + 1) / 2 ≤ h := le_max_left _ _
  have hh2 : (q + 1) / 2 ≤ h := le_max_right _ _
  have hh3 : h = (pa + 1) / 2 ∨ h = (q + 1) / 2 := by
    rcases le_total ((pa + 1) / 2) ((q + 1) / 2) with h' | h'
    · right; exact max_eq_right h'
    · left; exact max_eq_left h'
  set u : Bool := decide (q % 2 = 0) with hu
  have hu' : (if u then 1 else 0) = (if q % 2 = 0 then 1 else 0) := by
    simp [hu]
  -- sign of the first block and the remaining sum
  set y₁ : ℤ := if (k + (h - 1 : ℕ)) % 2 = 0 then 1 else -1 with hy₁
  set r₀ : ℤ := if (k + (h - 1 : ℕ)) % 2 = 0 then k else k + 1 with hr₀
  have hyr : y₁ + 2 * r₀ = p := by
    simp only [hy₁, hr₀]; split_ifs <;> omega
  have hr1 : -((h - 1 : ℕ) : ℤ) ≤ r₀ := by
    simp only [hr₀]; split_ifs <;> push_cast [Nat.cast_sub (show 1 ≤ h by omega)] at * <;> omega
  have hr2 : r₀ ≤ ((h - 1 : ℕ) : ℤ) := by
    simp only [hr₀]; split_ifs <;> push_cast [Nat.cast_sub (show 1 ≤ h by omega)] at * <;> omega
  have hr3 : (r₀ + ((h - 1 : ℕ) : ℤ)) % 2 = 0 := by
    simp only [hr₀]; split_ifs <;> omega
  obtain ⟨tl, hlen, hs, hsum, hd⟩ := exists_tail (h - 1) (q / 2 - (if u then 1 else 0)) r₀
    (by rw [hu']; split_ifs <;> omega) hr1 hr2 hr3
  refine ⟨⟨u, y₁⟩, tl, ?_, ?_, ?_, ?_⟩
  · intro B hB
    rcases List.mem_cons.mp hB with rfl | hB
    · simp only [hy₁]; split_ifs <;> simp
    · exact hs B hB
  · simp only [sumY, hsum]
    linarith
  · simp only [numD, hd]
    rw [hu']
    split_ifs <;> omega
  · simp only [numD, hd, List.length_cons, hlen, K]
    rw [hu']
    rw [max_def]
    split_ifs <;> omega

end Witness

end EdgeSpin
