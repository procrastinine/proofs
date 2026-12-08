import Kpz.Singlet.TL
import Kpz.Singlet.Words

/-! The Temperley--Lieb chain in path coordinates (lem:TL, lem:path-action,
lem:staggered).

The bonds of the open chain are indexed by natural numbers (`bond l` acts on the sites `l`,
`l+1`). A configuration `w` determines a walk on the tree; `stk w l` is its position after `l`
steps, as a reduced word. A bond changes only the position at one time, so it commutes with
every function of the positions at the other times; the staggered charge of the first `n` sites
is the alternating sum `F` of the position at time `n`. -/

noncomputable section
open Matrix

namespace Kpz.Singlet

variable {d L : ℕ}

/-- Discharges (in)equalities between explicit sites of the chain. -/
macro "fin_omega" : tactic => `(tactic| (simp only [Ne, Fin.ext_iff] <;> omega))

theorem tl_comm_sites (i j : Fin L) : (tl i j : Op d L) = tl j i := by
  ext w w'
  rw [tl_apply, tl_apply]
  exact if_congr ⟨fun h => ⟨h.1.symm, h.2.1.symm, fun k hj hi => h.2.2 k hi hj⟩,
    fun h => ⟨h.1.symm, h.2.1.symm, fun k hi hj => h.2.2 k hj hi⟩⟩ rfl rfl

/-- The Temperley--Lieb generator `e_l` on the bond between the sites `l` and `l+1` of the open
chain (zero if the bond does not exist). -/
def bond (l : ℕ) : Op d L := if h : l + 1 < L then tl ⟨l, by omega⟩ ⟨l + 1, h⟩ else 0

theorem bond_of_lt {l : ℕ} (h : l + 1 < L) :
    (bond l : Op d L) = tl ⟨l, by omega⟩ ⟨l + 1, h⟩ := dite_eq_left h

theorem bond_of_ge {l : ℕ} (h : L ≤ l + 1) : (bond l : Op d L) = 0 :=
  dite_eq_right (by omega)

/-- The Hamiltonian of the Temperley--Lieb chain is the Hamiltonian of `Kpz.Singlet.Defs` for
`J = 1`. -/
theorem hamiltonian_one :
    hamiltonian (1 : Matrix (Fin d) (Fin d) ℂ) L = ∑ l ∈ Finset.range L, (bond l : Op d L) := by
  rw [← Fin.sum_univ_eq_sum_range (fun l => (bond l : Op d L)) L]
  unfold hamiltonian
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold bond
  split_ifs with h
  · rw [tl_eq_singletBond]
  · rfl

theorem bond_transpose (l : ℕ) : (bond l : Op d L)ᵀ = bond l := by
  unfold bond; split_ifs
  · exact tl_transpose _ _
  · simp

theorem bond_conjTranspose (l : ℕ) : (bond l : Op d L)ᴴ = bond l := by
  unfold bond; split_ifs
  · exact tl_conjTranspose _ _
  · simp

/-- lem:TL: `e_l² = d e_l`. -/
theorem bond_mul_self (l : ℕ) : (bond l : Op d L) * bond l = (d : ℂ) • bond l := by
  unfold bond; split_ifs with h
  · exact tl_mul_self (by fin_omega)
  · simp

/-- lem:TL: `e_l e_{l+1} e_l = e_l`. -/
theorem bond_mul_succ_mul {l : ℕ} (h : l + 2 < L) :
    (bond l : Op d L) * bond (l + 1) * bond l = bond l := by
  rw [bond_of_lt (show l + 1 < L by omega), bond_of_lt (show l + 1 + 1 < L by omega)]
  exact tl_mul_tl_mul_tl (by fin_omega) (by fin_omega) (by fin_omega)

/-- lem:TL: `e_{l+1} e_l e_{l+1} = e_{l+1}`. -/
theorem bond_succ_mul_mul {l : ℕ} (h : l + 2 < L) :
    (bond (l + 1) : Op d L) * bond l * bond (l + 1) = bond (l + 1) := by
  rw [bond_of_lt (show l + 1 < L by omega), bond_of_lt (show l + 1 + 1 < L by omega),
    tl_comm_sites ⟨l + 1, _⟩ ⟨l + 1 + 1, _⟩, tl_comm_sites ⟨l, _⟩ ⟨l + 1, _⟩]
  exact tl_mul_tl_mul_tl (by fin_omega) (by fin_omega) (by fin_omega)

/-- lem:TL: `[e_l, e_m] = 0` for `|l - m| ≥ 2`. -/
theorem bond_commute {l m : ℕ} (h : l + 2 ≤ m) : Commute (bond l : Op d L) (bond m) := by
  unfold bond
  split_ifs with h1 h2 h2
  · exact tl_commute_tl (by fin_omega) (by fin_omega)
      (by fin_omega) (by fin_omega)
      (by fin_omega) (by fin_omega)
  · exact Commute.zero_right _
  · exact Commute.zero_left _
  · exact Commute.zero_left _

theorem bond_commute' {l m : ℕ} (h : l + 2 ≤ m ∨ m + 2 ≤ l) :
    Commute (bond l : Op d L) (bond m) := by
  rcases h with h | h
  · exact bond_commute h
  · exact (bond_commute h).symm

/-- The diagonal of a bond generator. -/
theorem bond_apply_self {l : ℕ} (h : l + 1 < L) (w : Config d L) :
    (bond l : Op d L) w w = if w ⟨l, by omega⟩ = w ⟨l + 1, h⟩ then 1 else 0 := by
  rw [bond_of_lt h, tl_apply_self]

/-! ### Path coordinates -/

/-- The position after `l` steps of the walk of the configuration `w` on the tree, as a reduced
word (sec:tree). -/
def stk (w : Config d L) (l : ℕ) : List (Fin d) := red ((List.ofFn w).take l)

@[simp] theorem stk_zero (w : Config d L) : stk w 0 = [] := by simp [stk]

theorem stk_succ (w : Config d L) {l : ℕ} (h : l < L) :
    stk w (l + 1) = push (stk w l) (w ⟨l, h⟩) := by
  unfold stk
  rw [List.take_succ_eq_append_getElem (by simpa using h), red_concat, List.getElem_ofFn]

theorem stk_succ_of_ge (w : Config d L) {l : ℕ} (h : L ≤ l) : stk w (l + 1) = stk w l := by
  unfold stk
  rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simpa using h)]

theorem reduced_stk (w : Config d L) (l : ℕ) : Reduced (stk w l) := reduced_red _

theorem length_stk_le (w : Config d L) (l : ℕ) : (stk w l).length ≤ l := by
  induction l with
  | zero => simp
  | succ l ih =>
    by_cases h : l < L
    · rw [stk_succ w h]
      have := length_push_le (stk w l) (w ⟨l, h⟩)
      omega
    · rw [stk_succ_of_ge w (by omega)]; omega

/-- The depth after `l` steps has the parity of `l`. -/
theorem neg_one_pow_length_stk (w : Config d L) {l : ℕ} (h : l ≤ L) :
    (-1 : ℝ) ^ (stk w l).length = (-1) ^ l := by
  induction l with
  | zero => simp
  | succ l ih =>
    have ih := ih (by omega)
    rw [stk_succ w (show l < L by omega)]
    rcases length_push_cases (stk w l) (w ⟨l, by omega⟩) with h' | h'
    · rw [← h', pow_succ] at ih
      rw [pow_succ, ← ih]; ring
    · rw [h', pow_succ, pow_succ, ih]

theorem stk_congr_lt {w w' : Config d L} {l : ℕ} (h : ∀ k : Fin L, k.val < l → w k = w' k) :
    stk w l = stk w' l := by
  induction l with
  | zero => simp
  | succ l ih =>
    have ih := ih fun k hk => h k (by omega)
    by_cases hl : l < L
    · rw [stk_succ w hl, stk_succ w' hl, ih, h ⟨l, hl⟩ (by simp)]
    · rw [stk_succ_of_ge w (by omega), stk_succ_of_ge w' (by omega), ih]

theorem stk_congr_ge {w w' : Config d L} {m : ℕ} (h0 : stk w m = stk w' m)
    (h : ∀ k : Fin L, m ≤ k.val → w k = w' k) : ∀ l, m ≤ l → stk w l = stk w' l := by
  intro l hl
  induction l, hl using Nat.le_induction with
  | base => exact h0
  | succ l hl ih =>
    by_cases hlL : l < L
    · rw [stk_succ w hlL, stk_succ w' hlL, ih, h ⟨l, hlL⟩ hl]
    · rw [stk_succ_of_ge w (by omega), stk_succ_of_ge w' (by omega), ih]

/-- Two equal consecutive letters return the walk to the same vertex. -/
theorem stk_add_two {w : Config d L} {l : ℕ} (h : l + 1 < L)
    (hw : w ⟨l, by omega⟩ = w ⟨l + 1, h⟩) : stk w (l + 2) = stk w l := by
  rw [stk_succ w h, stk_succ w (show l < L by omega), hw, push_push (reduced_stk w l)]

/-- lem:path-action: two configurations connected by the generator `e_l` have the
same walk except for the position at time `l+1`. -/
theorem stk_eq_of_tl {w w' : Config d L} {l : ℕ} (h : l + 1 < L)
    (h1 : w ⟨l, by omega⟩ = w ⟨l + 1, h⟩) (h2 : w' ⟨l, by omega⟩ = w' ⟨l + 1, h⟩)
    (h3 : AgreeOff w w' ⟨l, by omega⟩ ⟨l + 1, h⟩) {m : ℕ} (hm : m ≠ l + 1) :
    stk w m = stk w' m := by
  have hl : stk w l = stk w' l := stk_congr_lt fun k hk =>
    h3 k (by fin_omega) (by fin_omega)
  rcases Nat.lt_or_ge m (l + 1) with hml | hml
  · exact stk_congr_lt fun k hk =>
      h3 k (by fin_omega) (by fin_omega)
  · refine stk_congr_ge (m := l + 2) ?_ (fun k hk =>
      h3 k (by fin_omega) (by fin_omega)) m (by omega)
    rw [stk_add_two h h1, stk_add_two h h2, hl]

/-- lem:path-action (i): the generator `e_l` commutes with every diagonal operator
which is a function of the position of the walk at a time `m ≠ l+1`. -/
theorem bond_commute_diagonal_stk (f : List (Fin d) → ℂ) {l m : ℕ} (hm : m ≠ l + 1) :
    Commute (bond l : Op d L) (diagonal fun w => f (stk w m)) := by
  by_cases h : l + 1 < L
  · rw [bond_of_lt h]
    exact tl_commute_diagonal _ _ _ fun w w' h1 h2 h3 => by rw [stk_eq_of_tl h h1 h2 h3 hm]
  · rw [bond_of_ge (by omega)]; exact Commute.zero_left _

/-! ### The staggered charge -/

theorem siteOp_diagonal (i : Fin L) (f : Fin d → ℂ) :
    (siteOp i (diagonal f) : Op d L) = diagonal fun w => f (w i) := by
  ext w w'
  rw [siteOp, diagonal_apply, diagonal_apply]
  by_cases h : w = w'
  · subst h; simp
  · rw [ite_eq_right h]
    by_cases h' : w' = Function.update w i (w' i)
    · rw [ite_eq_left h', ite_eq_right]
      intro hi
      apply h
      rw [h', ← hi, Function.update_eq_self]
    · rw [ite_eq_right h']

/-- lem:staggered for configurations: the staggered charge of the first `n` sites is
the alternating sum along the position of the walk at time `n`. -/
theorem altSum_stk (q : Fin d → ℝ) (w : Config d L) {n : ℕ} (hn : n ≤ L) :
    altSum q (stk w n) = ∑ i : Fin L, if i.val < n then (-1 : ℝ) ^ i.val * q (w i) else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hnL : n < L := by omega
    rw [stk_succ w hnL, altSum_push, ih (by omega), neg_one_pow_length_stk w (by omega)]
    have : ∀ i : Fin L, (if i.val < n + 1 then (-1 : ℝ) ^ i.val * q (w i) else 0) =
        (if i.val < n then (-1 : ℝ) ^ i.val * q (w i) else 0) +
          (if i = ⟨n, hnL⟩ then (-1 : ℝ) ^ n * q (w ⟨n, hnL⟩) else 0) := by
      intro i
      by_cases h1 : i.val < n
      · rw [ite_eq_left h1, ite_eq_left (by omega), ite_eq_right (by fin_omega),
          add_zero]
      · by_cases h2 : i = ⟨n, hnL⟩
        · subst h2; simp
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right, add_zero]
          simp [Fin.ext_iff] at h2; omega
    simp_rw [this]
    rw [Finset.sum_add_distrib]
    simp

/-- The staggered charge `Σ_{i<n} (-1)^i q̂_i` of the first `n` sites in the Temperley--Lieb
picture (lem:alternating). -/
def stagCharge (q : Fin d → ℝ) (n : ℕ) : Op d L :=
  ∑ i : Fin L, if i.val < n then ((-1 : ℂ) ^ i.val) • siteOp i (diagonal fun a => (q a : ℂ))
    else 0

/-- lem:staggered: the staggered charge of the first `n` sites is the diagonal
operator `F(x_n)`. -/
theorem stagCharge_eq_diagonal (q : Fin d → ℝ) {n : ℕ} (hn : n ≤ L) :
    (stagCharge q n : Op d L) = diagonal fun w => ((altSum q (stk w n) : ℝ) : ℂ) := by
  unfold stagCharge
  ext w w'
  rw [Matrix.sum_apply, diagonal_apply]
  by_cases h : w = w'
  · subst h
    rw [ite_eq_left rfl, altSum_stk q w hn]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [Matrix.smul_apply, siteOp_diagonal, diagonal_apply_eq, smul_eq_mul]
      push_cast; ring
    · simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro i _
    split_ifs
    · rw [Matrix.smul_apply, siteOp_diagonal, diagonal_apply_ne _ h, smul_zero]
    · rfl

end Kpz.Singlet
