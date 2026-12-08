import EdgeSpin.LowerBound

/-!
# A path at the bound: the explicit witness

The net-flip word is a list of blocks.  Every block is one unflipped site followed by a run of
one (`S`) or two (`D`) flipped sites; after the last block all sites are unflipped.  The word is
indexed from a virtual site `0` (the leading unflipped site of the first block, not part of the
chain), so the chain sites `1, …, L` see the word `run₁ 0 run₂ 0 … run_h 0 0 …`.

The nearest-neighbour bond variables `b_i = s_i s_{i+1}` are chosen per block with sign `y`:
`S`: `(y, y)`, `D`: `(y, -y, y)` (entering cut, [internal bond], leaving cut), and the bond after
the last run gets `σ = -y_last`.  Then
`Δn₁ = 2 ∑ y - y₁`, `Δn₂ = -(2·#D + 1 - [first run double])`, `|F| = h + #D`.
This is the construction of the manuscript, with the sign bookkeeping done per block.
-/

namespace EdgeSpin

namespace Witness

open Finset

/-- A block: unflipped site, then a run of length 1 (`dbl = false`) or 2 (`dbl = true`);
`y = ±1` is the sign of its cut bonds. -/
structure Block where
  dbl : Bool
  y : ℤ

/-- Number of sites in a block. -/
def Block.len (B : Block) : ℕ := if B.dbl then 3 else 2

/-- Net-flip indicator of the word (virtual site `0` first). -/
def wf : List Block → ℕ → Bool
  | [], _ => false
  | B :: rest, i => if i < B.len then decide (0 < i) else wf rest (i - B.len)

/-- Nearest-neighbour bond variable `b_i` (bond `(i, i+1)`) of the word; `σ` is used for the
bond after the last run. -/
def wb (σ : ℤ) : List Block → ℕ → ℤ
  | [], i => if i = 0 then σ else 1
  | B :: rest, i =>
    if i < B.len then (if B.dbl = true ∧ i = 1 then -B.y else B.y) else wb σ rest (i - B.len)

def wlen : List Block → ℕ
  | [] => 0
  | B :: rest => B.len + wlen rest

def sumY : List Block → ℤ
  | [] => 0
  | B :: rest => B.y + sumY rest

def numD : List Block → ℕ
  | [] => 0
  | B :: rest => (if B.dbl then 1 else 0) + numD rest

def lastY : List Block → ℤ
  | [] => 0
  | [B] => B.y
  | _ :: B' :: rest => lastY (B' :: rest)

def Signs (l : List Block) : Prop := ∀ B ∈ l, B.y = 1 ∨ B.y = -1

lemma wf_zero : ∀ l : List Block, wf l 0 = false
  | [] => rfl
  | B :: _ => by unfold wf Block.len; split_ifs <;> simp_all

lemma wf_cons_one (B : Block) (r : List Block) : wf (B :: r) 1 = true := by
  unfold wf Block.len; split_ifs <;> simp_all

lemma wf_shift (B : Block) (r : List Block) (i : ℕ) : wf (B :: r) (B.len + i) = wf r i := by
  conv_lhs => unfold wf
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

lemma wb_shift (σ : ℤ) (B : Block) (r : List Block) (i : ℕ) :
    wb σ (B :: r) (B.len + i) = wb σ r i := by
  conv_lhs => unfold wb
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

lemma wlen_eq : ∀ l : List Block, wlen l = 2 * l.length + numD l
  | [] => rfl
  | B :: r => by
    have := wlen_eq r
    simp only [wlen, numD, List.length_cons, Block.len] at *
    split_ifs <;> omega

/-- Net flips lie inside the word. -/
lemma lt_wlen_of_wf : ∀ (l : List Block) (i : ℕ), wf l i = true → i < wlen l
  | [], i, h => by simp [wf] at h
  | B :: r, i, h => by
    simp only [wlen]
    by_cases hi : i < B.len
    · omega
    · have h' : wf r (i - B.len) = true := by unfold wf at h; rwa [ite_eq_right hi] at h
      have := lt_wlen_of_wf r _ h'
      omega

/-- Word connectivity: two consecutive unflipped sites are followed only by unflipped sites. -/
lemma wf_gap : ∀ (l : List Block) (i : ℕ), wf l i = false → wf l (i + 1) = false →
    ∀ j, i ≤ j → wf l j = false
  | [], _, _, _, _, _ => rfl
  | B :: r, i, h0, h1, j, hij => by
    by_cases hi : i < B.len
    · exfalso
      have hi0 : i = 0 := by
        unfold wf at h0; rw [ite_eq_left hi] at h0; simpa using h0
      subst hi0
      rw [wf_cons_one] at h1
      exact Bool.noConfusion h1
    · obtain ⟨i', rfl⟩ : ∃ i', i = B.len + i' := ⟨i - B.len, by omega⟩
      obtain ⟨j', rfl⟩ : ∃ j', j = B.len + j' := ⟨j - B.len, by omega⟩
      rw [wf_shift] at h0 ⊢
      rw [show B.len + i' + 1 = B.len + (i' + 1) by omega, wf_shift] at h1
      exact wf_gap r i' h0 h1 j' (by omega)

/-! ### The three sums over the virtual word -/

def nnTerm (σ : ℤ) (l : List Block) (i : ℕ) : ℤ :=
  if wf l i = wf l (i + 1) then 0 else wb σ l i

def nnnTerm (σ : ℤ) (l : List Block) (i : ℕ) : ℤ :=
  if wf l i = wf l (i + 2) then 0 else wb σ l i * wb σ l (i + 1)

def cntTerm (l : List Block) (i : ℕ) : ℕ := if wf l i then 1 else 0

lemma nnTerm_shift (σ : ℤ) (B : Block) (r : List Block) (x : ℕ) :
    nnTerm σ (B :: r) (B.len + x) = nnTerm σ r x := by
  unfold nnTerm
  rw [show B.len + x + 1 = B.len + (x + 1) by omega, wf_shift, wf_shift, wb_shift]

lemma nnnTerm_shift (σ : ℤ) (B : Block) (r : List Block) (x : ℕ) :
    nnnTerm σ (B :: r) (B.len + x) = nnnTerm σ r x := by
  unfold nnnTerm
  rw [show B.len + x + 2 = B.len + (x + 2) by omega,
    show B.len + x + 1 = B.len + (x + 1) by omega, wf_shift, wf_shift, wb_shift, wb_shift]

lemma cntTerm_shift (B : Block) (r : List Block) (x : ℕ) :
    cntTerm (B :: r) (B.len + x) = cntTerm r x := by
  unfold cntTerm
  rw [wf_shift]

lemma wf_cons_lt {B : Block} {r : List Block} {i : ℕ} (h : i < B.len) :
    wf (B :: r) i = decide (0 < i) := by
  rw [wf, ite_eq_left h]

lemma wb_cons_lt {σ : ℤ} {B : Block} {r : List Block} {i : ℕ} (h : i < B.len) :
    wb σ (B :: r) i = if B.dbl = true ∧ i = 1 then -B.y else B.y := by
  rw [wb, ite_eq_left h]

/-- Values of the word on a block `S = (0, 1)` and the first two sites after it. -/
lemma vals_S (σ y : ℤ) (r : List Block) :
    wf (⟨false, y⟩ :: r) 0 = false ∧ wf (⟨false, y⟩ :: r) 1 = true ∧
    wf (⟨false, y⟩ :: r) 2 = false ∧ wf (⟨false, y⟩ :: r) 3 = wf r 1 ∧
    wb σ (⟨false, y⟩ :: r) 0 = y ∧ wb σ (⟨false, y⟩ :: r) 1 = y ∧
    wb σ (⟨false, y⟩ :: r) 2 = wb σ r 0 := by
  refine ⟨wf_zero _, wf_cons_one _ _, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Block.len, wf_zero] using wf_shift ⟨false, y⟩ r 0
  · simpa [Block.len] using wf_shift ⟨false, y⟩ r 1
  · rw [wb_cons_lt (by simp [Block.len])]; simp
  · rw [wb_cons_lt (by simp [Block.len])]; simp
  · simpa [Block.len] using wb_shift σ ⟨false, y⟩ r 0

/-- Values of the word on a block `D = (0, 1, 1)` and the first two sites after it. -/
lemma vals_D (σ y : ℤ) (r : List Block) :
    wf (⟨true, y⟩ :: r) 0 = false ∧ wf (⟨true, y⟩ :: r) 1 = true ∧
    wf (⟨true, y⟩ :: r) 2 = true ∧ wf (⟨true, y⟩ :: r) 3 = false ∧
    wf (⟨true, y⟩ :: r) 4 = wf r 1 ∧
    wb σ (⟨true, y⟩ :: r) 0 = y ∧ wb σ (⟨true, y⟩ :: r) 1 = -y ∧
    wb σ (⟨true, y⟩ :: r) 2 = y ∧ wb σ (⟨true, y⟩ :: r) 3 = wb σ r 0 := by
  refine ⟨wf_zero _, wf_cons_one _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [wf_cons_lt (by simp [Block.len])]; simp
  · simpa [Block.len, wf_zero] using wf_shift ⟨true, y⟩ r 0
  · simpa [Block.len] using wf_shift ⟨true, y⟩ r 1
  · rw [wb_cons_lt (by simp [Block.len])]; simp
  · rw [wb_cons_lt (by simp [Block.len])]; simp
  · rw [wb_cons_lt (by simp [Block.len])]; simp
  · simpa [Block.len] using wb_shift σ ⟨true, y⟩ r 0

lemma sum_nn (σ : ℤ) : ∀ (l : List Block) (N : ℕ), wlen l ≤ N →
    ∑ i ∈ range N, nnTerm σ l i = 2 * sumY l
  | [], N, _ => by simp [nnTerm, wf, sumY]
  | B :: r, N, hN => by
    simp only [wlen] at hN
    obtain ⟨N', rfl⟩ : ∃ N', N = B.len + N' := ⟨N - B.len, by omega⟩
    rw [Finset.sum_range_add]
    simp only [nnTerm_shift]
    rw [sum_nn σ r N' (by omega)]
    have hloc : ∑ x ∈ range B.len, nnTerm σ (B :: r) x = 2 * B.y := by
      rcases B with ⟨d, y⟩
      cases d
      · obtain ⟨e0, e1, e2, -, w0, w1, -⟩ := vals_S σ y r
        simp only [Block.len, Bool.false_eq_true, ite_false, Finset.sum_range_succ,
          Finset.sum_range_zero, nnTerm, e0, e1, e2, w0, w1]
        simp
        ring
      · obtain ⟨e0, e1, e2, e3, -, w0, w1, w2, -⟩ := vals_D σ y r
        simp only [Block.len, ite_true, Finset.sum_range_succ,
          Finset.sum_range_zero, nnTerm, e0, e1, e2, e3, w0, w1, w2]
        simp
        ring
    rw [hloc]
    simp only [sumY]
    ring

lemma sum_nnn (σ : ℤ) : ∀ (l : List Block), Signs l → ∀ (N : ℕ), wlen l ≤ N →
    ∑ i ∈ range N, nnnTerm σ l i = -2 * (numD l : ℤ) + lastY l * σ
  | [], _, N, _ => by simp [nnnTerm, wf, numD, lastY]
  | B :: r, hs, N, hN => by
    simp only [wlen] at hN
    obtain ⟨N', rfl⟩ : ∃ N', N = B.len + N' := ⟨N - B.len, by omega⟩
    rw [Finset.sum_range_add]
    simp only [nnnTerm_shift]
    have hsr : Signs r := fun B' hB' => hs B' (List.mem_cons_of_mem _ hB')
    rw [sum_nnn σ r hsr N' (by omega)]
    have hy : B.y = 1 ∨ B.y = -1 := hs B List.mem_cons_self
    have hloc : ∑ x ∈ range B.len, nnnTerm σ (B :: r) x =
        -2 * (if B.dbl then 1 else 0) + (if wf r 1 = true then 0 else B.y * wb σ r 0) := by
      rcases B with ⟨d, y⟩
      simp only at hy
      have hy2 : y * y = 1 := by rcases hy with rfl | rfl <;> norm_num
      cases d
      · obtain ⟨e0, e1, e2, e3, w0, w1, w2⟩ := vals_S σ y r
        simp only [Block.len, Bool.false_eq_true, ite_false, Finset.sum_range_succ,
          Finset.sum_range_zero, nnnTerm, e0, e1, e2, e3, w0, w1, w2]
        by_cases hr : wf r 1 = true <;> simp [hr]
      · obtain ⟨e0, e1, e2, e3, e4, w0, w1, w2, w3⟩ := vals_D σ y r
        simp only [Block.len, ite_true, Finset.sum_range_succ,
          Finset.sum_range_zero, nnnTerm, e0, e1, e2, e3, e4, w0, w1, w2, w3]
        by_cases hr : wf r 1 = true <;> simp [hr] <;> linarith
    rw [hloc]
    cases r with
    | nil =>
      simp [wf, wb, numD, lastY]
    | cons B' r' =>
      rw [wf_cons_one]
      simp only [numD, lastY, ite_true]
      push_cast
      ring

lemma sum_cnt : ∀ (l : List Block) (N : ℕ), wlen l ≤ N →
    ∑ i ∈ range N, cntTerm l i = l.length + numD l
  | [], N, _ => by simp [cntTerm, wf, numD]
  | B :: r, N, hN => by
    simp only [wlen] at hN
    obtain ⟨N', rfl⟩ : ∃ N', N = B.len + N' := ⟨N - B.len, by omega⟩
    rw [Finset.sum_range_add]
    simp only [cntTerm_shift]
    rw [sum_cnt r N' (by omega)]
    have hloc : ∑ x ∈ range B.len, cntTerm (B :: r) x = 1 + (if B.dbl then 1 else 0) := by
      rcases B with ⟨d, y⟩
      cases d
      · obtain ⟨e0, e1, -⟩ := vals_S 0 y r
        simp only [Block.len, Bool.false_eq_true, ite_false, Finset.sum_range_succ,
          Finset.sum_range_zero, cntTerm, e0, e1]
        simp
      · obtain ⟨e0, e1, e2, -⟩ := vals_D 0 y r
        simp only [Block.len, ite_true, Finset.sum_range_succ,
          Finset.sum_range_zero, cntTerm, e0, e1, e2]
        simp
    rw [hloc]
    simp only [numD, List.length_cons]
    omega

/-- No three consecutive net flips (each run has length at most 2). -/
lemma wf_no_three : ∀ (l : List Block) (i : ℕ), wf l i = true → wf l (i + 1) = true →
    wf l (i + 2) = false
  | [], _, h, _ => by simp [wf] at h
  | B :: r, i, h0, h1 => by
    by_cases hi : i < B.len
    · rcases B with ⟨d, y⟩
      cases d
      · obtain ⟨e0, -, e2, -⟩ := vals_S 0 y r
        have hi' : i = 0 ∨ i = 1 := by simp [Block.len] at hi; omega
        rcases hi' with rfl | rfl
        · rw [e0] at h0; exact absurd h0 (by simp)
        · have h1' : wf (⟨false, y⟩ :: r) 2 = true := h1
          rw [e2] at h1'; exact absurd h1' (by simp)
      · obtain ⟨e0, -, -, e3, -⟩ := vals_D 0 y r
        have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by simp [Block.len] at hi; omega
        rcases hi' with rfl | rfl | rfl
        · rw [e0] at h0; exact absurd h0 (by simp)
        · exact e3
        · have h1' : wf (⟨true, y⟩ :: r) 3 = true := h1
          rw [e3] at h1'; exact absurd h1' (by simp)
    · obtain ⟨i', rfl⟩ : ∃ i', i = B.len + i' := ⟨i - B.len, by omega⟩
      rw [wf_shift] at h0
      rw [show B.len + i' + 1 = B.len + (i' + 1) by omega, wf_shift] at h1
      rw [show B.len + i' + 2 = B.len + (i' + 2) by omega, wf_shift]
      exact wf_no_three r i' h0 h1

end Witness

end EdgeSpin
