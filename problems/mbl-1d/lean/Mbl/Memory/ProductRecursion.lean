module

public import Mbl.Memory.Interaction

/-!
# Local recursion for a general complex quantum perturbation

Each step uses only the action of the perturbation on the current region.
The representative at this step agrees with the original perturbation
on all earlier commutators. Its finite support therefore allows the
trace cancellation argument to be applied in a fixed exterior sector.

-/

@[expose] public section

noncomputable section

namespace Mbl.Memory

open Matrix
open scoped Matrix.Norms.L2Operator

open Ising

namespace ProductSystem

variable {I : Type*} {S T : ℕ → Finset I} {m r : ℕ}

/-- Two nested families of regions. The intermediate sets `T` describe
the action of the perturbation. The sets `S` allow for the additional
dependence of the classical energy differences. -/
structure Nested (S T : ℕ → Finset I) (m : ℕ) : Prop where
  inner : ∀ r < m, S r ⊆ T r
  outer : ∀ r < m, T r ⊆ S (r + 1)

theorem Nested.subset (h : Nested S T m) {k : ℕ} (hr : r ≤ k) (hk : k ≤ m) : S r ⊆ S k := by
  induction k, hr using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ n _ ih =>
    exact (ih (Nat.le_of_succ_le hk)).trans ((h.inner n hk).trans (h.outer n hk))

theorem Nested.outer_subset (h : Nested S T m) (hr : r < m) : T r ⊆ S m :=
  (h.outer r hr).trans (h.subset hr le_rfl)

theorem Nested.last (h : Nested S T m) (hr : r < m) : T r ⊆ T (m - 1) := by
  by_cases he : r = m - 1
  · rw [he]
  · exact (h.outer r hr).trans
      ((h.subset (k := m - 1) (by omega) (by omega)).trans (h.inner _ (by omega)))

variable {σ : I → Type*} [DecidableEq I] [Fintype I]
    [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)]
    {D z : Config σ → ℝ} {V : Op σ} {M δ a : ℝ}

/-- The recursively dressed observable at a single order. -/
def layer (D : Config σ → ℝ) (V : Op σ) (z : Config σ → ℝ) : ℕ → Op σ
  | 0 => realDiag z
  | n + 1 => divide D (residual V (layer D V z n))

theorem layer_hermitian (D : Config σ → ℝ) (hv : V.IsHermitian) (z : Config σ → ℝ) (n : ℕ) :
    (layer D V z n).IsHermitian := by
  induction n with
  | zero => exact realDiag_hermitian _
  | succ n ih => exact divide_hermitian D (residual_skew hv ih)

/-- Local classical hypotheses and a bound on the size of a perturbation.
The perturbation and initial observable can be chosen after these
hypotheses have been verified. -/
structure Conditions (D : Config σ → ℝ) (S T : ℕ → Finset I) (m : ℕ) (M δ a : ℝ) : Prop where
  nested : Nested S T m
  range : ∀ r < m, Influence D (T r) (S (r + 1))
  gap : ∀ r < m, Gap D (T r) δ
  positive : 0 < δ
  mass_nonneg : 0 ≤ M
  ratio_nonneg : 0 ≤ a
  contraction : a < 1
  small : 2 * M ≤ a * δ

/-- All lower orders satisfy the same commutator recursion after
restricting the interaction at the current order. -/
theorem Recursion.restrict {P : ℕ → Op σ} {W : Op σ}
    (hp : Recursion (realDiag D) V P r)
    (hP : ∀ n ≤ r, OnSites (S n) (P n))
    (hS : Nested S T m) (hr : r ≤ m)
    (hw : ∀ A, OnSites (S r) A → residual V A = residual W A) :
    Recursion (realDiag D) W P r where
  start := hp.start
  step n hn := (hp.step n hn).trans (hw _ ((hP n hn.le).mono (hS.subset hn.le hr)))

/-- Summing a finite recursion leaves only the highest-order residual. -/
theorem Recursion.telescope {P : ℕ → Op σ}
    (hp : Recursion (realDiag D) V P r) :
    let X := ∑ n ∈ Finset.range (r + 1), P n
    (realDiag D + V) * X - X * (realDiag D + V) = -residual V (P r) := by
  induction r with
  | zero =>
    have he := sub_eq_zero.mp hp.start
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_mul, mul_add, he, residual]
    abel
  | succ k ih =>
    have he := ih ⟨hp.start, fun n hn => hp.step n (Nat.lt_succ_of_lt hn)⟩
    dsimp only at he ⊢
    rw [Finset.sum_range_succ _ (k + 1), mul_add, add_mul _ _ (realDiag D + V),
      add_sub_add_comm, he,
      add_mul, mul_add, add_sub_add_comm, hp.step k (Nat.lt_succ_self _)]
    unfold residual
    abel

namespace Conditions

variable (h : Conditions D S T m M δ a) (hv : Admissible V S T m M)
    (hz : OnSites (S 0) (realDiag z)) (hn : ‖realDiag z‖ ≤ 1)

include h hv in
theorem step (hr : r < m) (hp : Recursion (realDiag D) V (layer D V z) r)
    (hs : ∀ n ≤ r, OnSites (S n) (layer D V z n)) (hb : Rows (layer D V z r) (a ^ r)) :
    (realDiag D * layer D V z (r + 1) - layer D V z (r + 1) * realDiag D =
        residual V (layer D V z r)) ∧
      OnSites (S (r + 1)) (layer D V z (r + 1)) ∧
      Rows (layer D V z (r + 1)) (a ^ (r + 1)) := by
  obtain ⟨W, _, hw, hm, hc⟩ := hv.step r hr
  have hrec := hp.restrict hs h.nested hr.le hc
  have eq := hc _ (hs r le_rfl)
  have hpt := (hs r le_rfl).mono (h.nested.inner r hr)
  have hres : OnSites (T r) (residual V (layer D V z r)) := by
    rw [eq]
    exact (hpt.mul hw).sub (hw.mul hpt)
  have hdiag : ∀ x, residual V (layer D V z r) x x = 0 := by
    rw [eq]
    exact hrec.local_diag hw h.positive (h.gap r hr)
  have hrow : Rows (residual V (layer D V z r)) (2 * M * a ^ r) := by
    rw [eq]
    exact rows_residual hm hb h.mass_nonneg (pow_nonneg h.ratio_nonneg _)
  refine ⟨hres.divide_identity h.positive (h.gap r hr) hdiag,
    hres.divide_local (h.nested.outer r hr) (h.range r hr),
    hres.divide_rows hrow h.positive (h.gap r hr) ?_⟩
  exact (mul_le_mul_of_nonneg_right h.small (pow_nonneg h.ratio_nonneg r)).trans_eq
    (by rw [pow_succ]; ring)

include h hv hz hn

/-- The recursively defined matrices solve every commutator equation up
to order `r`, and the operator at each order is supported in its prescribed
region with geometric row bounds. -/
theorem valid (hr : r ≤ m) :
    Recursion (realDiag D) V (layer D V z) r ∧
      (∀ n ≤ r, OnSites (S n) (layer D V z n)) ∧
      (∀ n ≤ r, Rows (layer D V z n) (a ^ n)) := by
  induction r with
  | zero =>
    refine ⟨⟨?_, fun _ hm => (Nat.not_lt_zero _ hm).elim⟩, ?_, ?_⟩
    · simp only [layer, realDiag, Matrix.diagonal_mul_diagonal, mul_comm, sub_self]
    · intro n hn'
      obtain rfl := Nat.eq_zero_of_le_zero hn'
      exact hz
    · intro n hn'
      obtain rfl := Nat.eq_zero_of_le_zero hn'
      rw [pow_zero]
      exact rows_diagonal_of_contraction hn
  | succ k ih =>
    obtain ⟨hp, hs, hb⟩ := ih (Nat.le_of_succ_le hr)
    obtain ⟨he, hss, hbb⟩ := h.step hv hr hp hs (hb k le_rfl)
    refine ⟨⟨hp.start, ?_⟩, ?_, ?_⟩
    · intro n hnk
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hnk) with rfl | hlt
      · exact he
      · exact hp.step _ hlt
    · intro n hnk
      rcases eq_or_lt_of_le hnk with rfl | hlt
      · exact hss
      · exact hs _ (Nat.le_of_lt_succ hlt)
    · intro n hnk
      rcases eq_or_lt_of_le hnk with rfl | hlt
      · exact hbb
      · exact hb _ (Nat.le_of_lt_succ hlt)

theorem layer_bound (hr : r ≤ m) : ‖layer D V z r‖ ≤ a ^ r :=
  ((h.valid hv hz hn hr).2.2 r le_rfl).opNorm (pow_nonneg h.ratio_nonneg _)
    (layer_hermitian D hv.hermitian z r)

theorem distance_bound :
    ‖(∑ n ∈ Finset.range (m + 1), layer D V z n) - realDiag z‖ ≤ a / (1 - a) := by
  rw [Finset.sum_range_succ', layer, add_sub_cancel_right]
  calc
    _ ≤ ∑ n ∈ Finset.range m, ‖layer D V z (n + 1)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range m, a ^ (n + 1) := Finset.sum_le_sum fun _ hi =>
      h.layer_bound hv hz hn (Finset.mem_range.mp hi)
    _ ≤ a / (1 - a) := by
      simp only [pow_succ, ← Finset.sum_mul]
      rw [le_div_iff₀ (sub_pos.mpr h.contraction), mul_right_comm, geom_sum_mul_neg]
      exact (mul_le_mul_of_nonneg_right (sub_le_self _ (pow_nonneg h.ratio_nonneg _))
        h.ratio_nonneg).trans_eq (one_mul _)

/-- The full finite-order conclusion, with a local Hermitian approximation
and a bound on its commutator with the entire Hamiltonian. -/
theorem local_copy :
    ∃ P : Op σ, P.IsHermitian ∧ OnSites (S m) P ∧ ‖P - realDiag z‖ ≤ a / (1 - a) ∧
      ‖(realDiag D + V) * P - P * (realDiag D + V)‖ ≤ 2 * M * a ^ m := by
  obtain ⟨hp, hs, _⟩ := h.valid hv hz hn (le_refl m)
  refine ⟨_, sum_hermitian (layer_hermitian D hv.hermitian z) (Finset.range (m + 1)),
    onSites_sum _ ?_, h.distance_bound hv hz hn, ?_⟩
  · intro n hi
    have hnm := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact (hs n hnm).mono (h.nested.subset hnm le_rfl)
  · obtain ⟨W, hherm, _, hrow, he⟩ := hv.last
    have ht := hp.telescope
    dsimp only at ht
    rw [ht, norm_neg, he _ (hs _ le_rfl), residual, norm_sub_rev]
    refine (commutator_le _ _).trans ?_
    have hw := hrow.opNorm h.mass_nonneg hherm
    have hl := h.layer_bound hv hz hn (le_refl m)
    have hM := h.mass_nonneg
    gcongr

end Conditions

end ProductSystem
end Mbl.Memory
