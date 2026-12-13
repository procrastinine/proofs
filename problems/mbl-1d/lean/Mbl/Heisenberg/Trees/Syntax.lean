module

public import Mbl.Heisenberg.Rotation.Span

/-!
# Scalar terms in the interval expansion

Each tree represents a product of entries at a fixed input string. At a
commutator the flag specifies which operator acts first, and at an inverse
each auxiliary diagonal term uses one of the two endpoint strings. A mark
records one corner of an inverse. This is enough for upper bounds because
the product of at most three reciprocal losses is bounded by the cube of
the largest one, after replacing each factor smaller than one by one.

When testing lists of denominators one can replace a whole subtree by its
interval, shift and principal interval. The stop constructor is used only
for such replacements. It never occurs in a valid expansion term.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Finset

variable {b : Grid}

/-- Non-strict order of attachments during one sequence of rotations. -/
def Span.Precedes (I J : Span) : Prop :=
  I.len < J.len ∨ I.len = J.len ∧
    (I.residue < J.residue ∨ I.residue = J.residue ∧ I.lo ≤ J.lo)

inductive Tree (b : Grid) where
  | leaf (k : ℤ) (δ : Config b.volume)
  | comm (X Y : Tree b) (order : Bool)
  | inv0 (X : Tree b) (J : Span) (cL cR : Bool)
  | inv1 (X Y : Tree b) (J : Span) (cL cR tag : Bool)
  | inv2 (X Y Z : Tree b) (J : Span) (cL cR tag tag' : Bool)
  | stop (J : Span) (δ : Config b.volume) (P : Span) (mark : Bool)

namespace Tree

def span : Tree b → Span
  | leaf k _ => Span.initial b k
  | comm X Y _ => X.span.join Y.span
  | inv0 _ J .. | inv1 _ _ J .. | inv2 _ _ _ J .. | stop J .. => J

def shift : Tree b → Config b.volume
  | leaf _ δ | stop _ δ .. => δ
  | comm X Y _ => xor X.shift Y.shift
  | inv0 X .. | inv1 X .. | inv2 X .. => X.shift

def weight : Tree b → ℕ
  | leaf .. => 1
  | comm X Y _ | inv1 X Y .. => X.weight + Y.weight
  | inv0 X .. => X.weight
  | inv2 X Y Z .. => X.weight + Y.weight + Z.weight
  | stop J .. => J.len

def isInv : Tree b → Bool
  | leaf .. | comm .. => false
  | inv0 .. | inv1 .. | inv2 .. => true
  | stop _ _ _ mark => mark

def principal : Tree b → Span
  | inv0 X .. | inv1 X .. | inv2 X .. => X.span
  | stop _ _ P _ => P
  | T => T.span

/-- Empty intervals precede all actual steps. -/
def step : Tree b → Span
  | comm X .. => X.principal
  | _ => ⟨0,-1⟩

def key (X : Tree b) (J : Span) (cL cR : Bool) (s : Config b.volume) : Key b :=
  Key.transition b X.span.len (J.corner cL cR) s X.shift

/-- String at an auxiliary diagonal entry. -/
def endpoint (X : Tree b) (s : Config b.volume) (tag : Bool) : Config b.volume :=
  if tag then xor s X.shift else s

def keys : Tree b → Config b.volume → List (Key b)
  | leaf .., _ | stop .., _ => []
  | comm X Y order, s =>
    X.keys (Y.endpoint s (!order)) ++ Y.keys (X.endpoint s order)
  | inv0 X J l r, s => X.key J l r s :: X.keys s
  | inv1 X Y J l r t, s =>
    X.key J l r s :: (X.keys s ++ Y.keys (X.endpoint s t))
  | inv2 X Y Z J l r t u, s =>
    X.key J l r s :: (X.keys s ++ Y.keys (X.endpoint s t) ++ Z.keys (X.endpoint s u))

def cost (T : Tree b) (loss : Key b → ℝ) (s : Config b.volume) : ℝ :=
  3 * ((T.keys s).map loss).sum

/-- A nonzero commutator needs activity in at least one direction. -/
def Contact (X Y : Tree b) : Prop :=
  (∃ i ∈ active b X.shift, i ∈ Y.span.cells) ∨
  (∃ i ∈ active b Y.shift, i ∈ X.span.cells)

/-- Requirements on the principal input of an inverse. -/
structure Main (X : Tree b) (J : Span) (cL cR : Bool) : Prop where
  regular : X.isInv = false
  change : (active b X.shift).Nonempty
  earlier : X.step.len < X.span.len
  inside : (X.span.base b).Within (J.corner cL cR)
  outside : J.Within (X.span.outer b)

/-- Each extra input is a shorter diagonal term meeting the principal input. -/
structure Aux (Y X : Tree b) (J : Span) : Prop where
  regular : Y.isInv = false
  diagonal : Y.shift = fun _ => false
  shorter : Y.span.len < X.span.len
  inside : Y.span.Within J
  meets : Y.span.Meets X.span

/-- The geometric and ordering conditions used in the estimates. -/
inductive Valid : Tree b → Prop where
  | leaf {k : ℤ} {δ : Config b.volume}
      (hk : k ∈ b.cells) (hδ : active b δ ⊆ (Span.initial b k).cells) :
      Valid (leaf k δ)
  | comm {X Y : Tree b} {order : Bool}
      (hX : Valid X) (hY : Valid Y)
      (hInv : X.isInv = true) (hReg : Y.isInv = false)
      (hMeet : X.Contact Y) (hLen : X.principal.len ≤ Y.span.len)
      (hOrd : Y.step.Precedes X.principal) : Valid (comm X Y order)
  | inv0 {X : Tree b} {J : Span} {l r : Bool}
      (hX : Valid X) (hMain : X.Main J l r)
      (hJ : J = X.span.base b) : Valid (inv0 X J l r)
  | inv1 {X Y : Tree b} {J : Span} {l r t : Bool}
      (hX : Valid X) (hMain : X.Main J l r)
      (hY : Valid Y) (ha : Y.Aux X J)
      (hJ : J.cells ⊆ (X.span.base b).cells ∪ Y.span.cells) :
      Valid (inv1 X Y J l r t)
  | inv2 {X Y Z : Tree b} {J : Span} {l r t u : Bool}
      (hX : Valid X) (hMain : X.Main J l r)
      (hY : Valid Y) (ha : Y.Aux X J) (hZ : Valid Z) (ha' : Z.Aux X J)
      (hJ : J.cells ⊆ (X.span.base b).cells ∪ Y.span.cells ∪ Z.span.cells) :
      Valid (inv2 X Y Z J l r t u)

end Tree

end Mbl.Heisenberg.Rotation
