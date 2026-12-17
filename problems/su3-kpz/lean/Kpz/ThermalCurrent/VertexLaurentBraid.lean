import Kpz.ThermalCurrent.VertexLaurentWords

/-!
# Interchange of a quadratic polynomial with a Laurent series

We compare the three highest coefficients first. Each replacement
of a conjugated coefficient leaves an error of strictly higher degree.
Consequently we can remove every conjugated coefficient at any fixed
precision by finitely many multiplications.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Profile
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent.Laurent

universe u

variable {I : Type u} {α β : I → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] [∀ i, Nonempty (β i)]
    {d N k l n m p : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Lax Kpz.ThermalTransport.Auxiliary

variable {B : ∀ i, Series (α i) d} {M : Exchange α β}
    {X Y Z : Family (Pair α β)} {ε : Scale I}

abbrev Blocks (α β : I → Type) (d : ℕ) :=
  Matrix (Fin d) (Fin d) (Family (Pair α β))

def earlier (B : ∀ i, Series (α i) d) (β : I → Type)
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] (k : ℕ) : Blocks α β d :=
  Matrix.of fun i j => left β (letter B ⟨k,i,j,false⟩)

variable {Z D A H : Blocks α β d}

def hat (M : Exchange α β) (Z : Blocks α β d) : Blocks α β d :=
  Matrix.of fun i j => M.act (Z i j)

def Level (B : ∀ i, Series (α i) d) (M : Exchange α β) (q : Prop)
    (k : ℕ) (Z : Blocks α β d) := ∀ i j, Span B M q k (Z i j)

namespace Level

variable {q : Prop}

lemma add (hz : Level B M q k Z) (hd : Level B M q k D) :
    Level B M q k (Z+D) :=
  fun i j => (hz i j).add (hd i j)

lemma sub (hz : Level B M q k Z) (hd : Level B M q k D) :
    Level B M q k (Z-D) :=
  fun i j => (hz i j).sub (hd i j)

lemma mul (hz : Level B M q k Z) (hd : Level B M q l D) :
    Level B M q (k+l) (Z*D) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Span.sum fun b _ => (hz i b).mul (hd b j)

lemma mono (hz : Level B M q k Z) (hl : l ≤ k) : Level B M q l Z :=
  fun i j => (hz i j).mono hl

lemma dirty (hz : Level B M q k Z) : Level B M True k Z :=
  fun i j => (hz i j).dirty

lemma old (hk : 0 < k) : Level B M q k (earlier B β k) :=
  fun i j => .old ⟨k,i,j,false⟩ hk

lemma moved (hk : 0 < k) : Level B M True k (hat M (earlier B β k)) :=
  fun i j => .moved trivial ⟨k,i,j,false⟩ hk

end Level

/-- The coefficients of the fresh polynomial are `Z, D, 1`, in
increasing order, and `A` is the inverse of the constant term. -/
structure Braid (B : ∀ i, Series (α i) d) (M : Exchange α β)
    (Z D A : Blocks α β d) : Prop where
  constant : Level B M False 0 Z
  slope : Level B M False 0 D
  inverse : Level B M False 0 A
  unit : Z*A = 1
  linear : hat M D - D = earlier B β 1 - hat M (earlier B β 1)
  zero : hat M Z - Z = D * earlier B β 1 + earlier B β 2 -
    hat M (earlier B β 1) * hat M D - hat M (earlier B β 2)
  coeff : ∀ k, 0 < k →
    hat M (earlier B β k) * hat M Z + hat M (earlier B β (k+1)) * hat M D +
      hat M (earlier B β (k+2)) =
    Z * earlier B β k + D * earlier B β (k+1) + earlier B β (k+2)

namespace Braid

variable (braid : Braid B M Z D A)
include braid

lemma slope_shift : Level B M True 1 (hat M D - D) := by
  rw [braid.linear]
  exact (Level.old (by decide)).sub (.moved (by decide))

lemma shifted : Level B M True 0 (hat M D) := by
  have h := (braid.slope_shift.mono (Nat.zero_le _)).add braid.slope.dirty
  rwa [sub_add_cancel] at h

lemma constant_shift : Level B M True 1 (hat M Z - Z) := by
  rw [braid.zero]
  have h₁ : Level B M True 1 (D * earlier B β 1) :=
    (braid.slope.dirty.mul (.old (by decide))).mono (by decide)
  have h₂ : Level B M True 1 (hat M (earlier B β 1) * hat M D) :=
    ((Level.moved (by decide)).mul braid.shifted).mono (by decide)
  exact ((h₁.add ((Level.old (by decide)).mono (by decide))).sub h₂).sub
    ((Level.moved (by decide)).mono (by decide))

lemma replace_coeff (hk : 0 < k) :
    Level B M True (k+1) (hat M (earlier B β k) - Z * earlier B β k * A) := by
  have h₁ : Level B M True (k+1) (D * earlier B β (k+1) + earlier B β (k+2)) :=
    ((braid.slope.dirty.mul (.old (by omega))).mono (by omega)).add
      ((Level.old (by omega)).mono (by omega))
  have h₂ : Level B M True (k+1)
      (hat M (earlier B β (k+1)) * hat M D + hat M (earlier B β (k+2))) :=
    (((Level.moved (by omega)).mul braid.shifted).mono (by omega)).add
      ((Level.moved (by omega)).mono (by omega))
  have h₃ := (Level.moved (B := B) (M := M) hk).mul braid.constant_shift
  have h₄ := ((h₁.sub h₂).sub h₃).mul braid.inverse.dirty
  have hu : hat M (earlier B β k) - Z * earlier B β k * A =
      (D * earlier B β (k+1) + earlier B β (k+2) -
        (hat M (earlier B β (k+1)) * hat M D + hat M (earlier B β (k+2))) -
        hat M (earlier B β k) * (hat M Z - Z)) * A := by
    have ht := braid.coeff k hk
    rw [show _ - hat M (earlier B β k) * (hat M Z - Z) =
        hat M (earlier B β k) * Z - Z * earlier B β k from ?_]
    · rw [sub_mul,mul_assoc _ Z A,braid.unit,mul_one]
    rw [add_assoc,add_assoc (Z * earlier B β k)] at ht
    rw [mul_sub, eq_sub_of_add_eq ht]
    abel
  rw [hu]
  exact h₄

lemma resolves : Resolves B M := by
  rintro ⟨k,i,j,b⟩ hk
  change 0 < k at hk
  have h₁ : Level B M False k (Z * earlier B β k * A) :=
    ((braid.constant.mul (.old hk)).mul braid.inverse).mono (by omega)
  have h₂ := braid.replace_coeff hk i j
  cases b with
  | false => exact ⟨_,h₁ i j,h₂⟩
  | true =>
    refine ⟨_,(h₁ i j).star,?_⟩
    have h₃ := h₂.star
    change Dirty B M _ (dagger (M.act (left β (letter B ⟨k,i,j,false⟩)) - _)) at h₃
    rw [dagger_sub,Exchange.act_star,left_star,letter_dag] at h₃
    exact h₃

end Braid
end Kpz.ThermalCurrent.Laurent
