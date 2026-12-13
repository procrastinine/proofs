module

public import Squeezing.WeakAxisTraceBasis

@[expose] public section

/-!
# Counting pairs in the product basis

An unordered pair has two orientations, while a pair with one endpoint
fixed has a unique remaining endpoint.
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} [NeZero N] {b : ℕ} {g a h : ℝ} {v w : Space N}

namespace Trace
open GraphSpin.Quench (single double double_iff single_z)
open HybridProduct


def ordered (N : ℕ) := univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2

def word (p : Fin N × Fin N) := double p.1 p.2

omit [NeZero N] in
theorem multiplicity (x : Config N) : ((ordered N).filter fun p => word p = x).card ≤ 2 := by
  let s := (ordered N).filter fun p => word p = x
  by_cases he : s.Nonempty
  · obtain ⟨⟨i,j⟩,h⟩ := he
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    have hn : i ≠ j := (mem_filter.mp h₁).2
    have hs : s ⊆ {(i,j),(j,i)} := by
      rintro ⟨k,l⟩ hk
      have hw : double i j = double k l := h₂.trans (mem_filter.mp hk).2.symm
      simpa only [mem_insert,mem_singleton,Prod.mk.injEq] using (double_iff hn k l).mp hw
    exact (card_le_card hs).trans ((card_insert_le _ _).trans (by simp))
  change s.card ≤ 2
  rw [not_nonempty_iff_eq_empty.mp he,card_empty]
  decide

omit [NeZero N] in
theorem pair_bound (v : Space N) :
    ∑ p ∈ ordered N, ‖amplitude v p.1 p.2‖^2 ≤ 2*‖v‖^2 := by
  rw [←sum_fiberwise (ordered N) word (fun p => ‖amplitude v p.1 p.2‖^2),
    ←DiffuseSpin.ket_parseval v,mul_sum]
  apply sum_le_sum
  intro x _
  refine (sum_congr rfl (g := fun _ => ‖⟪ket x,v⟫_ℂ‖^2) fun p hp => ?_).le.trans ?_
  · change ‖⟪ket (word p),v⟫_ℂ‖^2 = _
    rw [(mem_filter.mp hp).2]
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast multiplicity x) (sq_nonneg _)

omit [NeZero N] in
theorem fixed_bound (v : Space N) (j : Fin N) :
    ∑ i, ‖amplitude v i j‖^2 ≤ ‖v‖^2 := by
  rw [←DiffuseSpin.ket_parseval v]
  apply sum_le_sum_of_injOn (fun i => double i j) _ (subset_univ _)
  · exact fun _ _ => le_rfl
  · exact fun _ _ _ => sq_nonneg _
  intro k _ l _ he
  by_cases hk : k = j
  · by_cases hl : l = j
    · exact hk.trans hl.symm
    have ht := (double_iff hl k j).mp he.symm
    grind
  have ht := (double_iff hk l j).mp he
  grind

end Trace
end Squeezing.WeakAxis
