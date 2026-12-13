module

public import Mbl.LateTime.PairGap
public import Mbl.Localization.Entanglement.LargestPhase

/-!
# One zero frequency and all directed energy differences

Diagonal pairs are combined before estimating coefficients of a
reduced density matrix. When unequal pair sums are separated by δ,
all retained frequencies are distinct and are separated by δ as well.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Entanglement

open Matrix Finset Mbl.Memory Mbl.LateTime
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate


namespace Transition

variable {I : Type*} [Fintype I]

/-- A single zero mode together with one mode per ordered off-diagonal pair. -/
abbrev Index (I : Type*) [Fintype I] := Option (univ (α := I)).offDiag

def energy (E : I → ℝ) : Index I → ℝ
  | none => 0
  | some a => E a.val.1 - E a.val.2

variable {E : I → ℝ} {δ : ℝ}

lemma nonzero (h : PairGap E δ) (a : (univ (α := I)).offDiag) :
    δ ≤ |energy E (some a)| := by
  have ha := (mem_offDiag.mp a.property).2.2
  have hh := h.difference_separation a.val.1 a.val.2 a.val.1 a.val.1 ha
    (fun he => ha (congrArg Prod.snd he).symm)
  simpa only [energy, sub_self, sub_zero] using hh

lemma separated (h : PairGap E δ) (a b : Index I) (hne : a ≠ b) :
    δ ≤ |energy E a - energy E b| := by
  cases a with
  | none =>
    cases b with
    | none => exact False.elim (hne rfl)
    | some b => simpa only [energy, zero_sub, abs_neg] using nonzero h b
  | some a =>
    cases b with
    | none => simpa only [energy, sub_zero] using nonzero h a
    | some b =>
      exact h.difference_separation _ _ _ _ (mem_offDiag.mp a.property).2.2
        (fun he => hne (congrArg some (Subtype.ext he)))

lemma injective (h : PairGap E δ) (hδ : 0 < δ) : Function.Injective (energy E) := by
  intro a b he
  by_contra hne
  exact hδ.not_ge (by simpa only [he, sub_self, abs_zero] using separated h a b hne)

lemma multiplicity (h : PairGap E δ) (hδ : 0 < δ) (a : Index I) :
    (univ.filter (fun b => energy E b = energy E a)).card ≤ 1 := by
  classical
  have hs : univ.filter (fun b => energy E b = energy E a) ⊆ {a} :=
    fun b hb => mem_singleton.mpr (injective h hδ (mem_filter.mp hb).2)
  exact (card_le_card hs).trans_eq (card_singleton _)

lemma sum_all {A : Type*} [AddCommMonoid A] (f : I × I → A) :
    ∑ i, ∑ j, f (i,j) = ∑ i, f (i,i) + ∑ a : (univ (α := I)).offDiag, f a.val := by
  classical
  rw [← sum_product', ← diag_union_offDiag, sum_union (disjoint_diag_offDiag _),
    sum_diag, sum_coe_sort _ f]

lemma star_phase (e t : ℝ) : star (phase e t) = phase (-e) t := by
  simp only [phase, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_neg, Complex.ofReal_neg, neg_mul]

end Transition

end Mbl.Localization.Entanglement
