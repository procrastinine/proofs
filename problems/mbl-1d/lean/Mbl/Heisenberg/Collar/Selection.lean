module

public import Mbl.Heisenberg.Collar.Uniqueness

/-!
# Conservation of a diagonal charge by the rotation

The iteration constructing the spectral projection preserves every
diagonal selection rule of the perturbation. Projecting and normalizing
the columns therefore preserves the same rule.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Collar

open Matrix Finset Mbl.Memory Spectral Filter
open scoped Matrix.Norms.L2Operator Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A X : Mat ι} {e d : ι → ℝ} {δ r : ℝ}

lemma commute_diag_iff :
    Commute A (realDiag d) ↔ ∀ i j, d i ≠ d j → A i j = 0 := by
  constructor
  · intro h i j hij
    have he := congrArg (fun Y : Mat ι => Y i j) h.eq
    simp only [realDiag,mul_diagonal,diagonal_mul] at he
    have hh : ((d i:ℂ) - (d j:ℂ)) * A i j = 0 := by
      rw [sub_mul,← he,mul_comm,sub_self]
    exact (mul_eq_zero.mp hh).resolve_left
      (sub_ne_zero.mpr (Complex.ofReal_injective.ne hij))
  · intro h
    rw [Commute,SemiconjBy]
    ext i j
    rw [realDiag,mul_diagonal,diagonal_mul]
    by_cases hh : d i = d j
    · rw [hh,mul_comm]
    rw [h i j hh,mul_zero,zero_mul]

lemma step_conserves (e : ι → ℝ) (s : Finset ι)
    (ha : Commute A (realDiag d)) (hx : Commute X (realDiag d)) :
    Commute (step e s A X) (realDiag d) := by
  have hs := (select_diag s d).add_left hx
  have h₁ := (hs.mul_left ha).sub_left (ha.mul_left hs)
  refine commute_diag_iff.mpr fun i j hij => ?_
  simp only [step,Matrix.of_apply,commute_diag_iff.mp (hx.mul_left hx) i j hij,
    commute_diag_iff.mp h₁ i j hij,neg_zero,zero_div,ite_self]

lemma cell_conserves (h : Small A δ r) (he : Gaps e δ)
    (ha : Commute A (realDiag d)) (i : ι) : Commute (cell e A i) (realDiag d) := by
  have hn (n : ℕ) : Commute (approx e {i} A n) (realDiag d) := by
    induction n with
    | zero => exact Commute.zero_left _
    | succ n ih => exact step_conserves _ _ ha ih
  have ht := h.approx_tendsto (he i)
  refine (select_diag {i} d).add_left ?_
  exact tendsto_nhds_unique (ht.mul_const (realDiag d)) ((ht.const_mul (realDiag d)).congr
    fun n => (hn n).eq.symm)

lemma columns_conserve (h : Small A δ r) (he : Gaps e δ) (ha : Commute A (realDiag d)) :
    Commute (columns e A) (realDiag d) := by
  refine commute_diag_iff.mpr fun i j hij => ?_
  rw [columns_apply,commute_diag_iff.mp (cell_conserves h he ha j) i j hij,zero_div]

end Mbl.Heisenberg.Collar
