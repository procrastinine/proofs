module

public import Mbl.Heisenberg.Trees.Scale

/-!
# Counting lists of binary words

Two delimiters separate entries and rows. To allow a common upper bound
on length, we also permit padding. Starting from the empty state there
are at most five choices at each step.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Packet

open Finset

abbrev Row := List ℕ
abbrev Code := List Row

def rowCost : Row → ℕ
  | [] => 1
  | n :: t => Nat.log 2 n + 2 + rowCost t

def size (L : Code) : ℕ := (L.map rowCost).sum

@[simp] lemma size_cons (v : Row) (L : Code) : size (v :: L) = rowCost v + size L := by
  simp [size]

@[simp] lemma size_append (L M : Code) : size (L ++ M) = size L + size M := by
  simp [size]

structure State where
  x : ℕ
  row : Row
  rows : Code
  deriving DecidableEq

def step (s : State) (k : Fin 5) : State :=
  match k.val with
  | 0 => s
  | 1 => ⟨2*s.x, s.row, s.rows⟩
  | 2 => ⟨2*s.x+1, s.row, s.rows⟩
  | 3 => ⟨0,s.x::s.row,s.rows⟩
  | _ => ⟨0,[],s.row::s.rows⟩

def states : ℕ → Finset State
  | 0 => {⟨0,[],[]⟩}
  | n+1 => ((states n) ×ˢ (univ : Finset (Fin 5))).image (fun p => step p.1 p.2)

private lemma card_states (n : ℕ) : (states n).card ≤ 5^n := by
  induction n with
  | zero => simp [states]
  | succ n ih =>
    rw [states,pow_succ]
    refine card_image_le.trans ?_
    rw [card_product,card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ ih

private lemma advance {s : State} {n : ℕ} (h : s ∈ states n) (k : Fin 5) :
    step s k ∈ states (n+1) :=
  mem_image.mpr ⟨(s,k), mem_product.mpr ⟨h,mem_univ _⟩,rfl⟩

private lemma monotone : Monotone states :=
  monotone_nat_of_le_succ fun _ _ h => advance h 0

private lemma writeNat {v : Row} {L : Code} {n : ℕ} (h : (⟨0,v,L⟩ : State) ∈ states n)
    (x : ℕ) : (⟨x,v,L⟩ : State) ∈ states (n+Nat.log 2 x+1) := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases hx : x < 2
    · have hh := Nat.log_of_lt hx
      rw [hh,Nat.add_zero]
      interval_cases x
      · exact advance h 0
      · exact advance h 2
    have hy := ih (x/2) (by omega)
    rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) (by omega : 2 ≤ x),← Nat.add_assoc]
    by_cases hp : x = 2*(x/2)
    · have hw : (⟨2*(x/2),v,L⟩ : State) ∈ states (n + Nat.log 2 (x/2) + 1 + 1) :=
        advance hy 1
      rwa [← hp] at hw
    · have hw : (⟨2*(x/2)+1,v,L⟩ : State) ∈ states (n + Nat.log 2 (x/2) + 1 + 1) :=
        advance hy 2
      rwa [show 2*(x/2)+1 = x by omega] at hw

private lemma writeRow {L : Code} {n : ℕ} (h : (⟨0,[],L⟩ : State) ∈ states n)
    (v : Row) : (⟨0,[],v::L⟩ : State) ∈ states (n+rowCost v) := by
  suffices hv : (⟨0,v,L⟩ : State) ∈ states (n+rowCost v - 1) by
    have hp : 1 ≤ rowCost v := by cases v <;> simp [rowCost]; omega
    have hz := advance hv 4
    rw [Nat.sub_add_cancel (show 1 ≤ n + rowCost v by omega)] at hz
    exact hz
  induction v with
  | nil => simpa [rowCost] using h
  | cons x v ih =>
    have hp : 1 ≤ rowCost v := by cases v <;> simp [rowCost]; omega
    rw [rowCost,show n + (Nat.log 2 x + 2 + rowCost v) - 1 =
        n + rowCost v - 1 + Nat.log 2 x + 1 + 1 by omega]
    exact advance (writeNat ih x) 3

private lemma writeCode (L : Code) : (⟨0,[],L⟩ : State) ∈ states (size L) := by
  induction L with
  | nil => simp [size,states]
  | cons v L ih =>
    rw [size_cons,Nat.add_comm]
    exact writeRow ih v

def words (n : ℕ) : Finset Code := (states n).image State.rows

theorem card_words (n : ℕ) : (words n).card ≤ 5^n :=
  card_image_le.trans (card_states n)

theorem mem_words {n : ℕ} {L : Code} (h : size L ≤ n) : L ∈ words n :=
  mem_image.mpr ⟨_,monotone h (writeCode L),rfl⟩

end Mbl.Heisenberg.Rotation.Packet
