import Kpz.Singlet.LiebRobinson
import Kpz.Singlet.Recolour

/-! Localization of the dynamics of the Temperley--Lieb chain (eq:singlet-LR).

If an operator `A` commutes with all bond generators outside the bonds `a, …, b`, its evolution
under the full Hamiltonian is approximated by the evolution under the bonds at distance at most
`r` from `a, …, b`, with an error `‖A‖ e^{4κ|t|} 4^{-(r+1)}` in the Hilbert--Schmidt norm. This is
`Kpz.Singlet.lieb_robinson` applied to the shells of bonds at distance `k` from `a, …, b`. -/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.Frobenius

namespace Kpz.Singlet

variable {d L : ℕ}

/-- The bonds at distance `k` from the bonds `a, …, b`. -/
def shell (a b k : ℕ) : Op d L :=
  ∑ l ∈ range L, if (k = 0 ∧ a ≤ l ∧ l ≤ b) ∨ (1 ≤ k ∧ (l + k = a ∨ l = b + k)) then bond l else 0

/-- The Hamiltonian of the bonds at distance at most `r` from the bonds `a, …, b`. -/
def win (a b r : ℕ) : Op d L := ∑ l ∈ range L, if a ≤ l + r ∧ l ≤ b + r then bond l else 0

theorem partialH_shell {a b : ℕ} (hab : a ≤ b) (r : ℕ) :
    partialH (shell (d := d) (L := L) a b) (r + 1) = win a b r := by
  induction r with
  | zero =>
    rw [partialH_succ, partialH_zero, zero_add]
    unfold shell win
    refine Finset.sum_congr rfl fun l _ => ?_
    refine if_congr ?_ rfl rfl
    constructor
    · rintro (⟨-, h1, h2⟩ | ⟨h, -⟩)
      · exact ⟨by omega, by omega⟩
      · omega
    · rintro ⟨h1, h2⟩
      exact Or.inl ⟨rfl, by omega, by omega⟩
  | succ r ih =>
    rw [partialH_succ, ih]
    unfold shell win
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h1 : a ≤ l + r ∧ l ≤ b + r
    · rw [ite_eq_left h1, ite_eq_right (by omega), add_zero, ite_eq_left (by omega)]
    · rw [ite_eq_right h1, zero_add]
      refine if_congr ?_ rfl rfl
      constructor
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · omega
        · omega
      · rintro ⟨h2, h3⟩
        exact Or.inr ⟨by omega, by omega⟩

theorem shell_conjTranspose (a b k : ℕ) : (shell a b k : Op d L)ᴴ = shell a b k := by
  unfold shell
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs
  · exact bond_conjTranspose l
  · simp

theorem shell_commute {a b : ℕ} (hab : a ≤ b) {k k' : ℕ} (h : k + 2 ≤ k') :
    Commute (shell a b k : Op d L) (shell a b k') := by
  unfold shell
  refine Commute.sum_left _ _ _ fun l _ => Commute.sum_right _ _ _ fun l' _ => ?_
  split_ifs with h1 h2 h2
  · exact bond_commute' (by omega)
  · exact Commute.zero_right _
  · exact Commute.zero_left _
  · exact Commute.zero_left _

theorem shell_commute_of {a b : ℕ} {A : Op d L}
    (hA : ∀ l, (l < a ∨ b < l) → Commute (bond l : Op d L) A) {k : ℕ} (hk : 1 ≤ k) :
    Commute (shell a b k : Op d L) A := by
  unfold shell
  refine Commute.sum_left _ _ _ fun l _ => ?_
  split_ifs with h1
  · exact hA l (by omega)
  · exact Commute.zero_left _

theorem norm_bond_commutator_le (l : ℕ) (Y : Op d L) :
    ‖bond l * Y - Y * bond l‖ ≤ 2 * d * ‖Y‖ :=
  norm_commutator_le_of_sq (bond_conjTranspose l) (Nat.cast_nonneg d)
    (by rw [bond_mul_self]; push_cast; rfl) Y

theorem norm_shell_commutator_le (a b k : ℕ) (Y : Op d L) :
    ‖shell a b k * Y - Y * shell a b k‖ ≤ ((2 * d * (b - a + 3) : ℕ) : ℝ) * ‖Y‖ := by
  classical
  unfold shell
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ l ∈ range L,
      ‖(if (k = 0 ∧ a ≤ l ∧ l ≤ b) ∨ (1 ≤ k ∧ (l + k = a ∨ l = b + k)) then bond l else 0) * Y -
        Y * (if (k = 0 ∧ a ≤ l ∧ l ≤ b) ∨ (1 ≤ k ∧ (l + k = a ∨ l = b + k)) then
          (bond l : Op d L) else 0)‖ ≤
      if l ∈ Icc a b ∪ {a - k, b + k} then 2 * (d : ℝ) * ‖Y‖ else 0 := by
    intro l _
    by_cases h1 : (k = 0 ∧ a ≤ l ∧ l ≤ b) ∨ (1 ≤ k ∧ (l + k = a ∨ l = b + k))
    · have hmem : l ∈ Icc a b ∪ {a - k, b + k} := by
        simp only [mem_union, mem_Icc, mem_insert, mem_singleton]
        omega
      rw [ite_eq_left h1, ite_eq_left hmem]
      exact norm_bond_commutator_le l Y
    · rw [ite_eq_right h1, zero_mul, mul_zero, sub_zero, norm_zero]
      split_ifs
      · positivity
      · exact le_rfl
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((range L).filter fun l => l ∈ Icc a b ∪ {a - k, b + k}).card ≤ b - a + 3 := by
    refine (Finset.card_le_card (fun l hl => (Finset.mem_filter.1 hl).2)).trans ?_
    refine (Finset.card_union_le _ _).trans ?_
    have h2 : ({a - k, b + k} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    rw [Nat.card_Icc]
    omega
  have h0 : 0 ≤ 2 * (d : ℝ) * ‖Y‖ := by positivity
  calc (((range L).filter fun l => l ∈ Icc a b ∪ {a - k, b + k}).card : ℝ) * (2 * (d : ℝ) * ‖Y‖)
      ≤ ((b - a + 3 : ℕ) : ℝ) * (2 * (d : ℝ) * ‖Y‖) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) h0
    _ = ((2 * d * (b - a + 3) : ℕ) : ℝ) * ‖Y‖ := by push_cast; ring

/-- Lieb--Robinson comparison for the evolution of an operator localized on the bonds
`a, …, b` (eq:singlet-LR). -/
theorem lr_window {a b : ℕ} (hab : a ≤ b) {A : Op d L}
    (hA : ∀ l, (l < a ∨ b < l) → Commute (bond l : Op d L) A) {r R : ℕ} (hrR : r ≤ R) (t : ℝ) :
    ‖evo (win a b R) t A - evo (win a b r) t A‖ ≤
      ‖A‖ * Real.exp (4 * ((2 * d * (b - a + 3) : ℕ) : ℝ) * |t|) / 4 ^ (r + 1) := by
  rw [← partialH_shell hab, ← partialH_shell hab]
  exact lieb_robinson (fun k => shell_conjTranspose a b k) (fun k l h => shell_commute hab h)
    (fun k hk => shell_commute_of hA hk) (Nat.cast_nonneg _)
    (fun k Y => norm_shell_commutator_le a b k Y) (by omega) t

/-- A window containing all bonds is the full Hamiltonian. -/
theorem win_eq_tlH {a b R : ℕ} (h1 : a ≤ R) (h2 : L ≤ b + R + 1) : (win a b R : Op d L) = tlH d L := by
  unfold win tlH
  refine Finset.sum_congr rfl fun l hl => ?_
  have := Finset.mem_range.1 hl
  rw [ite_eq_left (by omega)]

theorem win_conjTranspose (a b r : ℕ) : (win a b r : Op d L)ᴴ = win a b r := by
  unfold win
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs
  · exact bond_conjTranspose l
  · simp

/-- An operator commuting with all bonds of a window is invariant under its dynamics. -/
theorem win_commute_of {a b r : ℕ} {A : Op d L}
    (hA : ∀ l, a ≤ l + r → l ≤ b + r → Commute (bond l : Op d L) A) :
    Commute (win a b r : Op d L) A := by
  unfold win
  refine Commute.sum_left _ _ _ fun l _ => ?_
  split_ifs with h1
  · exact hA l h1.1 h1.2
  · exact Commute.zero_left _

end Kpz.Singlet
