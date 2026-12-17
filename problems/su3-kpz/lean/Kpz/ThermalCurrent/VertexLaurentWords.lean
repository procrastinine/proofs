import Kpz.ThermalCurrent.VertexLaurentLift

/-!
# Filtered words in the two register families

A letter from an earlier row has the degree of the coefficient
that supplied it. Bounded matrices on a new register have degree
zero. We temporarily allow conjugated letters when estimating the
error made by moving the new row through the earlier ones.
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

def letter (B : ∀ i, Series (α i) d) (a : Index d) : Family α :=
  fun i => entry (B i) a

def Index.dag (a : Index d) : Index d := {a with adjoint := !a.adjoint}

lemma letter_dag (a : Index d) : dagger (letter B a) = letter B a.dag := by
  ext1 i
  simp [dagger,letter,entry,Index.dag,pick]
  split <;> simp_all

inductive Span (B : ∀ i, Series (α i) d) (M : Exchange α β) (allow : Prop) :
    ℕ → Family (Pair α β) → Prop where
  | free {X : Family β} (hx : Uniform X) : Span B M allow 0 (right α X)
  | old (a : Index d) (ha : 0 < a.degree) :
      Span B M allow a.degree (left β (letter B a))
  | moved (h : allow) (a : Index d) (ha : 0 < a.degree) :
      Span B M allow a.degree (M.act (left β (letter B a)))
  | add {k : ℕ} {X Y : Family (Pair α β)}
      (hx : Span B M allow k X) (hy : Span B M allow k Y) :
      Span B M allow k (X+Y)
  | mul {k l : ℕ} {X Y : Family (Pair α β)}
      (hx : Span B M allow k X) (hy : Span B M allow l Y) :
      Span B M allow (k+l) (X*Y)
  | mono {k l : ℕ} {X : Family (Pair α β)}
      (hx : Span B M allow k X) (hl : l ≤ k) : Span B M allow l X
  | zero {k : ℕ} : Span B M allow k 0

abbrev Clean (B : ∀ i, Series (α i) d) (M : Exchange α β) := Span B M False
abbrev Dirty (B : ∀ i, Series (α i) d) (M : Exchange α β) := Span B M True

namespace Span

variable {q : Prop}

lemma one : Span B M q 0 1 := by
  simpa only [map_one] using free (B := B) (M := M) (allow := q) (uniform_one (α := β))

lemma neg (hx : Span B M q k X) : Span B M q k (-X) := by
  have hu : Uniform (-1:Family β) := by
    obtain ⟨C,hC,hY⟩ := uniform_one (α := β)
    exact ⟨C,hC,fun i => by rw [Pi.neg_apply,norm_neg]; exact hY i⟩
  simpa only [map_neg,map_one,mul_neg,mul_one,Nat.add_zero] using hx.mul (.free hu)

lemma sub (hx : Span B M q k X) (hy : Span B M q k Y) : Span B M q k (X-Y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma sum {J : Type*} {S : Finset J} {f : J → Family (Pair α β)}
    (hf : ∀ i ∈ S, Span B M q k (f i)) : Span B M q k (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (mem_insert_self ..)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

lemma star (hx : Span B M q k X) : Span B M q k (dagger X) := by
  induction hx with
  | free h => rw [right_star]; exact .free h.adjoint
  | old a ha => rw [left_star,letter_dag]; exact .old a.dag ha
  | moved h a ha => rw [Exchange.act_star,left_star,letter_dag]; exact .moved h a.dag ha
  | add _ _ x y => rw [dagger_add]; exact x.add y
  | @mul k l _ _ _ _ x y => rw [dagger_mul,Nat.add_comm k]; exact y.mul x
  | mono _ hl x => exact x.mono hl
  | zero =>
    rw [show dagger (0:Family (Pair α β)) = 0 from funext fun _ => conjTranspose_zero]
    exact .zero

lemma dirty (hx : Span B M q k X) : Dirty B M k X := by
  induction hx with
  | free h => exact .free h
  | old a ha => exact .old a ha
  | moved _ a ha => exact .moved trivial a ha
  | add _ _ x y => exact x.add y
  | mul _ _ x y => exact x.mul y
  | mono _ hl x => exact x.mono hl
  | zero => exact .zero

lemma order (hx : Span B M q k X) (hb : ∀ a, Order ε a.degree (letter B a)) :
    Order ε k X := by
  induction hx with
  | free h => exact (h.order ε).right
  | old a _ => exact (hb a).left
  | moved _ a _ => exact M.order (hb a).left
  | add _ _ x y => exact x.add y
  | mul _ _ x y => exact x.mul y
  | mono _ hl x => exact x.mono hl
  | zero =>
    intro n
    refine ⟨0,le_rfl,fun i => ?_⟩
    rw [zero_mul,Pi.zero_apply]
    exact Moment.zero n

end Span

def Resolves (B : ∀ i, Series (α i) d) (M : Exchange α β) :=
  ∀ a : Index d, 0 < a.degree → ∃ Y, Clean B M a.degree Y ∧
    Dirty B M (a.degree+1) (M.act (left β (letter B a)) - Y)

namespace Resolves

variable (hrz : Resolves B M)
include hrz

lemma step (hx : Dirty B M k X) :
    ∃ Y, Clean B M k Y ∧ Dirty B M (k+1) (X-Y) := by
  induction hx with
  | free hu => exact ⟨_,.free hu,by rw [sub_self]; exact .zero⟩
  | old a ha => exact ⟨_,.old a ha,by rw [sub_self]; exact .zero⟩
  | moved _ a ha => exact hrz a ha
  | @add k X Y _ _ x y =>
    obtain ⟨A,hA,hX⟩ := x
    obtain ⟨D,hD,hY⟩ := y
    refine ⟨A+D,hA.add hD,?_⟩
    rw [add_sub_add_comm]
    exact hX.add hY
  | @mul k l X Y _ hy x y =>
    obtain ⟨A,hA,hX⟩ := x
    obtain ⟨D,hD,hY⟩ := y
    refine ⟨A*D,hA.mul hD,?_⟩
    rw [show X*Y-A*D = (X-A)*Y+A*(Y-D) by noncomm_ring]
    exact ((hX.mul hy).mono (by omega)).add ((hA.dirty.mul hY).mono (by omega))
  | mono _ hl x =>
    obtain ⟨A,hA,hX⟩ := x
    exact ⟨_,hA.mono hl,hX.mono (by omega)⟩
  | zero => exact ⟨0,.zero,by rw [sub_zero]; exact .zero⟩

lemma to_degree (hx : Dirty B M k X) (p : ℕ) :
    ∃ Y, Clean B M k Y ∧ Dirty B M p (X-Y) := by
  suffices ∀ n : ℕ, ∃ Y, Clean B M k Y ∧ Dirty B M (k+n) (X-Y) by
    obtain ⟨Y,hY,hr⟩ := this p
    exact ⟨Y,hY,hr.mono (by omega)⟩
  intro n
  induction n with
  | zero => exact ⟨0,.zero,by rw [sub_zero,Nat.add_zero]; exact hx⟩
  | succ n ih =>
    obtain ⟨Y,hY,hr⟩ := ih
    obtain ⟨Z,hZ,hr'⟩ := hrz.step hr
    refine ⟨Y+Z,hY.add (hZ.mono (by omega)),?_⟩
    rw [← sub_sub,← Nat.add_assoc]
    exact hr'

end Resolves
end Kpz.ThermalCurrent.Laurent
