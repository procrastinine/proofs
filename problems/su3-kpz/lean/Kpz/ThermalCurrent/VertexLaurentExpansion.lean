import Kpz.ThermalCurrent.VertexLaurentScale

/-!
# Separation of early words and fresh coefficients

We retain the precise total degree when expanding the leading term.
For the higher corrections it suffices to know a lower bound. Both
properties are preserved by concatenation of the old words.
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

abbrev Valid (w : List (Index d)) := ∀ a ∈ w, 0 < a.degree

def tokens (B : ∀ i, Series (α i) d) (w : List (Index d)) : Family α :=
  fun i => word (entry (B i)) w

@[simp] lemma tokens_nil : tokens B [] = 1 := rfl

lemma tokens_cons (a : Index d) (w : List (Index d)) :
    tokens B (a::w) = letter B a * tokens B w := rfl

lemma tokens_append (v w : List (Index d)) : tokens B (v++w) = tokens B v * tokens B w :=
  funext fun _ => word_append _ _

def mirror (w : List (Index d)) := (w.map Index.dag).reverse

lemma mirror_weight (w : List (Index d)) :
    weight Index.degree (mirror w) = weight Index.degree w := by
  simp only [mirror,weight,List.map_reverse,List.sum_reverse,List.map_map]
  rfl

lemma mirror_valid {w : List (Index d)} (hw : Valid w) : Valid (mirror w) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
  exact hw b hb

lemma tokens_dag (w : List (Index d)) : dagger (tokens B w) = tokens B (mirror w) := by
  induction w with
  | nil =>
    rw [show mirror ([]:List (Index d)) = [] from rfl,tokens_nil]
    exact funext fun _ => conjTranspose_one
  | cons a w ih =>
    rw [show mirror (a::w) = mirror w ++ [a.dag] by simp [mirror],tokens_cons,
      tokens_append,tokens_cons,tokens_nil,mul_one,dagger_mul,ih,letter_dag]

lemma commute_mul (X X' : Family α) (Y Y' : Family β) :
    left β X * right α Y * (left β X' * right α Y') =
      left β (X*X') * right α (Y*Y') := by
  rw [map_mul,map_mul,mul_assoc,← mul_assoc (right α Y),← (commute X' Y).eq]
  simp only [mul_assoc]

inductive Expansion (B : ∀ i, Series (α i) d) (τ : Scale I) (g : ℕ → Prop)
    (n : ℕ) : Family (Pair α β) → Prop where
  | term (w : List (Index d)) (hw : Valid w) (h : g (weight Index.degree w))
      {X : Family β} (hx : Bound τ n X) :
      Expansion B τ g n (left β (tokens B w) * right α X)
  | zero : Expansion B τ g n (0 : Family (Pair α β))
  | add {X Y : Family (Pair α β)} (hx : Expansion B τ g n X) (hy : Expansion B τ g n Y) :
      Expansion B τ g n (X+Y)

variable {τ : Scale I} {g f e : ℕ → Prop}

namespace Expansion

lemma mono (hx : Expansion B τ g n X) (h : ∀ k, g k → f k) (hm : m ≤ n) :
    Expansion B τ f m X := by
  induction hx with
  | term w hw h₀ hf => exact .term w hw (h _ h₀) (hf.mono hm)
  | zero => exact .zero
  | add _ _ x y => exact x.add y

lemma mul (hx : Expansion B τ g n X) (hy : Expansion B τ f m Y)
    (h : ∀ k l, g k → f l → e (k+l)) :
    Expansion B τ e (n+m) (X*Y) := by
  induction hx with
  | zero => rw [zero_mul]; exact .zero
  | add _ _ x y => rw [add_mul]; exact x.add y
  | @term w hw h₁ X hX =>
    induction hy with
    | zero => rw [mul_zero]; exact .zero
    | add _ _ x y => rw [mul_add]; exact x.add y
    | @term v hv h₂ Y hY =>
      rw [commute_mul,← tokens_append]
      refine .term (w++v) ?_ ?_ (hX.mul hY)
      · intro a ha
        exact (List.mem_append.mp ha).elim (hw a) (hv a)
      · rw [weight_append]
        exact h _ _ h₁ h₂

lemma star (hx : Expansion B τ g n X) : Expansion B τ g n (dagger X) := by
  induction hx with
  | zero =>
    rw [show dagger (0:Family (Pair α β)) = 0 from funext fun _ => conjTranspose_zero]
    exact .zero
  | add _ _ x y => rw [dagger_add]; exact x.add y
  | term w hw h₀ hf =>
    rw [dagger_mul,right_star,left_star,tokens_dag,← (commute ..).eq]
    exact .term (mirror w) (mirror_valid hw) (by rwa [mirror_weight]) hf.star

lemma fresh {X : Family β} (hx : Bound τ n X) (h : g 0) :
    Expansion B τ g n (right α X) := by
  simpa only [tokens_nil,map_one,one_mul] using
    (term (B := B) (g := g) [] (by simp [Valid]) h hx)

lemma raw {w : List (Index d)} (hw : Valid w) (h : g (weight Index.degree w)) :
    Expansion B τ g 0 (left β (tokens B w)) := by
  simpa only [map_one,mul_one] using
    (term (B := B) (g := g) w hw h (Bound.one (τ := τ) (F := fun i => Mat (β i))))

lemma neg (hx : Expansion B τ g n X) : Expansion B τ g n (-X) := by
  induction hx with
  | zero => rw [neg_zero]; exact .zero
  | add _ _ x y => rw [neg_add]; exact x.add y
  | term w hw h₀ hf =>
    simpa only [map_neg,mul_neg] using term (B := B) (g := g) w hw h₀ hf.neg

lemma sub (hx : Expansion B τ g n X) (hy : Expansion B τ g n Y) :
    Expansion B τ g n (X-Y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma sum {J : Type*} {S : Finset J} {f : J → Family (Pair α β)}
    (hf : ∀ i ∈ S, Expansion B τ g n (f i)) : Expansion B τ g n (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (mem_insert_self ..)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

end Expansion

lemma Span.expand (hx : Clean B M k X) (τ : Scale I) :
    Expansion B τ (k ≤ ·) 0 X := by
  induction hx with
  | free h => exact .fresh (h.bound _) le_rfl
  | old a ha =>
    have hu : Expansion B τ (a.degree ≤ ·) 0 (left β (tokens B [a])) :=
      .raw (by simp [Valid,ha]) (by simp)
    rwa [tokens_cons,tokens_nil,mul_one] at hu
  | moved h _ _ => exact h.elim
  | zero => exact .zero
  | add _ _ x y => exact x.add y
  | mul _ _ x y => exact x.mul y fun _ _ => Nat.add_le_add
  | mono _ hl x => exact x.mono (fun _ => hl.trans) le_rfl

end Kpz.ThermalCurrent.Laurent
