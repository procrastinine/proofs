module

public import Mbl.Heisenberg.Interpretation.Statement
public import Mbl.LateTime.Pauli

/-!
# Unit Heisenberg exchange

Writing the bond in the configuration basis as half a swap minus a
quarter of the identity includes both the spin flips and the diagonal
interaction. Here we check the factor against S = (X,Y,Z)/2.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Experiment

open Matrix Mbl.Memory Mbl.Memory.Ising
open scoped Matrix.Norms.L2Operator

variable {Λ : Finset ℤ} {i j : ↥Λ}

private lemma swap_eq (h : i ≠ j) (s : State Λ) :
    swapSites i j s = if s i = s j then s else flip j (flip i s) := by
  funext k
  simp only [swapSites, Function.comp_apply]
  by_cases hi : k = i
  · subst k
    rw [Equiv.swap_apply_left]
    cases ha : s i <;> cases hb : s j <;> simp [ha,flip_other h]
  by_cases hj : k = j
  · subst k
    rw [Equiv.swap_apply_right]
    cases ha : s i <;> cases hb : s j <;> simp [hb,flip_other h.symm]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  split <;> simp [flip_other hi,flip_other hj]

private lemma yy (h : i ≠ j) :
    siteY i * siteY j = -((siteZ i * siteZ j) * (siteX i * siteX j)) := by
  rw [siteY,siteY,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.I_mul_I,
    neg_smul,one_smul,Matrix.mul_assoc (siteZ i), ← Matrix.mul_assoc (siteZ j),
    (siteZ_commute_siteX h.symm).eq,Matrix.mul_assoc (siteX i) (siteZ j),siteZ_siteX,
    Matrix.mul_neg,Matrix.mul_neg,← Matrix.mul_assoc (siteZ i),siteZ_siteX,Matrix.neg_mul,
    neg_neg]

private lemma swap_formula (h : i ≠ j) :
    (1/2:ℂ) • swapOp i j - (1/4:ℂ) • (1 : Operator Λ) =
      (1/4:ℂ) • (siteX i * siteX j + siteY i * siteY j + siteZ i * siteZ j) := by
  rw [yy h, Matrix.mul_assoc (siteZ i)]
  ext s r
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply, Matrix.neg_apply,swapOp,Matrix.of_apply,swap_eq h,siteZ,
    realDiag,diagonal_mul,diagonal_apply,siteX_mul]
  simp only [siteX, Matrix.of_apply,spin]
  cases s i <;> cases s j <;> simp only [Bool.false_eq_true,
    Bool.true_eq_false,↓reduceIte,Complex.ofReal_neg,Complex.ofReal_one] <;>
    by_cases hsr : s = r <;> simp only [hsr,↓reduceIte] <;> ring

/-- The precise Pauli formula for every bond with both ends in the volume. -/
theorem bond_eq_pauli {x : ℤ} (hl : x ∈ Λ) (hr : x+1 ∈ Λ) :
    let a : ↥Λ := ⟨x,hl⟩
    let b : ↥Λ := ⟨x+1,hr⟩
    bond Λ x = (1/4:ℂ) • (siteX a * siteX b + siteY a * siteY b + siteZ a * siteZ b) := by
  rw [bond,dite_eq_left (And.intro hl hr)]
  exact swap_formula (fun h => by have := congrArg Subtype.val h; dsimp at this; omega)

end Mbl.Heisenberg.Experiment
