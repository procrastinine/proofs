import Kpz.Profile.ScatterOrbitTrace
import Kpz.Profile.ScatterFlatten

/-!
# Operators on the support of a pencil inclusion

We need the same trace splitting after conjugating local observables
by arbitrarily long products. It is enough to check intertwining for
the physical blocks of a single gate, in both directions. These block
identities are preserved by multiplication and adjoint.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.CurrentBound Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Profile.Scatter.Pencil

variable {ι κ d β γ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype d] [LinearOrder d] [Fintype β] [DecidableEq β]
  {P : Pencil d (Matrix ι ι ℂ)} {Q : Pencil d (Matrix κ κ ℂ)}

structure Matches (P : Pencil d (Matrix ι ι ℂ)) (Q : Pencil d (Matrix κ κ ℂ))
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) : Prop where
  forward : P.Consistent Q A B
  backward : ∀ U, P.Embeds Q U → Uᴴ * B = A * Uᴴ

namespace Matches

variable {A A' : Matrix ι ι ℂ} {B B' : Matrix κ κ ℂ}

lemma one : P.Matches Q 1 1 := ⟨fun _ _ => by rw [Matrix.mul_one, Matrix.one_mul], fun _ _ => by rw [Matrix.mul_one, Matrix.one_mul]⟩

lemma zero : P.Matches Q 0 0 := by
  constructor <;> intro U _ <;> rw [Matrix.mul_zero, Matrix.zero_mul]

lemma add (h : P.Matches Q A B) (h' : P.Matches Q A' B') :
    P.Matches Q (A + A') (B + B') := by
  constructor
  · intro U hu
    rw [Matrix.mul_add, Matrix.add_mul, h.forward U hu, h'.forward U hu]
  intro U hu
  rw [Matrix.mul_add, Matrix.add_mul, h.backward U hu, h'.backward U hu]

lemma sub (h : P.Matches Q A B) (h' : P.Matches Q A' B') :
    P.Matches Q (A - A') (B - B') := by
  constructor
  · intro U hu
    rw [Matrix.mul_sub, Matrix.sub_mul, h.forward U hu, h'.forward U hu]
  intro U hu
  rw [Matrix.mul_sub, Matrix.sub_mul, h.backward U hu, h'.backward U hu]

lemma smul (z : ℂ) (h : P.Matches Q A B) : P.Matches Q (z • A) (z • B) := by
  constructor
  · intro U hu
    rw [Matrix.mul_smul, Matrix.smul_mul, h.forward U hu]
  intro U hu
  rw [Matrix.mul_smul, Matrix.smul_mul, h.backward U hu]

lemma mul (h : P.Matches Q A B) (h' : P.Matches Q A' B') :
    P.Matches Q (A * A') (B * B') := by
  constructor
  · intro U hu
    rw [← Matrix.mul_assoc, h.forward U hu, Matrix.mul_assoc, h'.forward U hu, Matrix.mul_assoc]
  intro U hu
  rw [← Matrix.mul_assoc, h.backward U hu, Matrix.mul_assoc, h'.backward U hu, Matrix.mul_assoc]

lemma adjoint (h : P.Matches Q A B) : P.Matches Q Aᴴ Bᴴ := by
  constructor
  · intro U hu
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose (h.backward U hu).symm
  intro U hu
  simpa only [conjTranspose_mul] using congrArg Matrix.conjTranspose (h.forward U hu).symm

lemma sum [Fintype γ] {A : γ → Matrix ι ι ℂ} {B : γ → Matrix κ κ ℂ}
    (h : ∀ i, P.Matches Q (A i) (B i)) :
    P.Matches Q (∑ i, A i) (∑ i, B i) := by
  constructor
  · intro U hu
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact sum_congr rfl fun i _ => (h i).forward U hu
  intro U hu
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact sum_congr rfl fun i _ => (h i).backward U hu

lemma linear (i j : d) : P.Matches Q (P.S i j) (Q.S i j) :=
  ⟨fun _ h => h.linear i j, fun _ h => h.linear_adj i j⟩

lemma constant (i j : d) : P.Matches Q (P.C i j) (Q.C i j) :=
  ⟨fun _ h => h.constant i j, fun _ h => h.constant_adj i j⟩

end Matches

def Blocks (P : Pencil d (Matrix ι ι ℂ)) (Q : Pencil d (Matrix κ κ ℂ))
    (A : Matrix (ι × β) (ι × β) ℂ) (B : Matrix (κ × β) (κ × β) ℂ) : Prop :=
  ∀ i j, P.Matches Q (blkM A i j) (blkM B i j)

namespace Blocks

variable {A A' : Matrix (ι × β) (ι × β) ℂ} {B B' : Matrix (κ × β) (κ × β) ℂ}

lemma one : P.Blocks Q (1 : Matrix (ι × β) (ι × β) ℂ) 1 := by
  intro i j
  change P.Matches Q (flatten.symm (1 : Matrix (ι × β) (ι × β) ℂ) i j)
    (flatten.symm (1 : Matrix (κ × β) (κ × β) ℂ) i j)
  rw [map_one, map_one, Matrix.one_apply, Matrix.one_apply]
  split
  · exact Matches.one
  exact Matches.zero

lemma adjoint (h : P.Blocks Q A B) : P.Blocks Q Aᴴ Bᴴ :=
  fun i j => (h j i).adjoint

lemma mul (h : P.Blocks Q A B) (h' : P.Blocks Q A' B') :
    P.Blocks Q (A * A') (B * B') := by
  intro i j
  change P.Matches Q (flatten.symm (A * A') i j) (flatten.symm (B * B') i j)
  rw [map_mul, map_mul, Matrix.mul_apply, Matrix.mul_apply]
  exact Matches.sum fun k => (h i k).mul (h' k j)

lemma sum [Fintype γ] {A : γ → Matrix (ι × β) (ι × β) ℂ}
    {B : γ → Matrix (κ × β) (κ × β) ℂ}
    (h : ∀ i, P.Blocks Q (A i) (B i)) : P.Blocks Q (∑ i, A i) (∑ i, B i) := by
  intro i j
  change P.Matches Q (flatten.symm (∑ k, A k) i j) (flatten.symm (∑ k, B k) i j)
  rw [map_sum, map_sum, Matrix.sum_apply, Matrix.sum_apply]
  exact Matches.sum fun k => h k i j

lemma aux {M : Matrix ι ι ℂ} {N : Matrix κ κ ℂ} (h : P.Matches Q M N) :
    P.Blocks Q (auxHom ι β M) (auxHom κ β N) := by
  intro i j
  rw [auxHom_apply, auxHom_apply, blkM_kron, blkM_kron]
  exact h.smul _

lemma site (M : Matrix β β ℂ) : P.Blocks Q (siteHom ι β M) (siteHom κ β M) := by
  intro i j
  rw [siteHom_apply, siteHom_apply, blkM_kron, blkM_kron]
  exact Matches.one.smul _

end Blocks

end Kpz.Profile.Scatter.Pencil
