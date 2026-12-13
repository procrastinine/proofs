module

public import Quench.FK.Spin
public import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Parallel transport in an open Potts configuration

A permutation on each edge specifies how to identify colours. The ordered
product along a path transports the colour at its terminal vertex back to
the initial vertex. In each component there is one free choice of a colour
fixed by every product around a loop. We allow a nonabelian group so the
choice of order also works for several different defects.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

variable {V E G C : Type*} [Group G]

/-- A walk using only open edges, with its transport in the group. -/
inductive Walk (ends : E → V × V) (g : E → G) (ω : Finset E) : V → V → G → Prop
  | edge {e : E} (h : e ∈ ω) : Walk ends g ω (ends e).1 (ends e).2 (g e)
  | refl (x : V) : Walk ends g ω x x 1
  | symm {x y : V} {p : G} (h : Walk ends g ω x y p) : Walk ends g ω y x p⁻¹
  | trans {x y z : V} {p r : G} (h : Walk ends g ω x y p) (k : Walk ends g ω y z r) :
    Walk ends g ω x z (p*r)

namespace Walk

variable {ends : E → V × V} {g : E → G} {ω η : Finset E} {x y : V} {p : G}

theorem mono (h : Walk ends g ω x y p) (he : ω ⊆ η) : Walk ends g η x y p := by
  induction h with
  | edge e => exact edge (he e)
  | refl x => exact refl x
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik

theorem connected (h : Walk ends g ω x y p) : links ends ω x y := by
  induction h with
  | edge he => exact links_le.mp le_rfl _ he
  | refl x => exact (links ends ω).refl' x
  | symm _ ih => exact (links ends ω).symm' ih
  | trans _ _ ih ik => exact (links ends ω).trans' ih ik

theorem exists_of_connected (g : E → G) (h : links ends ω x y) :
    ∃ p, Walk ends g ω x y p := by
  let r : Setoid V := ⟨fun a b => ∃ p, Walk ends g ω a b p,
    fun a => ⟨1, refl a⟩, fun ⟨_, ha⟩ => ⟨_, ha.symm⟩,
    fun ⟨_, ha⟩ ⟨_, hb⟩ => ⟨_, ha.trans hb⟩⟩
  have hr : links ends ω ≤ r := links_le.mpr fun e he => ⟨_, edge he⟩
  exact hr h

variable (ends g ω) [MulAction G C]

def along (x : V) : G :=
  (exists_of_connected (ends := ends) (ω := ω) (x := x) (y := (Quotient.mk (links ends ω) x).out)
    g (Quotient.eq.mp (Quotient.out_eq _).symm)).choose

theorem along_spec (x : V) :
    Walk ends g ω x (Quotient.mk (links ends ω) x).out (along ends g ω x) :=
  (exists_of_connected g (Quotient.eq.mp (Quotient.out_eq _).symm)).choose_spec

/-- All the open-edge transport equations hold. -/
def compatible (c : V → C) : Prop :=
  ∀ e ∈ ω, c (ends e).1 = g e • c (ends e).2

/-- The choice at a component representative must be fixed by its holonomy. -/
def fixed (k : Quotient (links ends ω)) (a : C) : Prop :=
  ∀ p, Walk ends g ω k.out k.out p → p • a = a

def extend (a : Quotient (links ends ω) → C) (x : V) :=
  along ends g ω x • a (Quotient.mk (links ends ω) x)

variable {ends g ω}

theorem apply {c : V → C} (h : Walk ends g ω x y p) (hc : compatible ends g ω c) :
    c x = p • c y := by
  induction h with
  | edge he => exact hc _ he
  | refl x => rw [one_smul]
  | symm _ ih => rw [ih, inv_smul_smul]
  | trans _ _ ih ik => rw [ih, ik, mul_smul]

theorem compatible_extend {a : Quotient (links ends ω) → C}
    (ha : ∀ k, fixed ends g ω k (a k)) : compatible ends g ω (extend ends g ω a) := by
  intro e he
  let x := (ends e).1
  let y := (ends e).2
  have h : Walk ends g ω x y (g e) := edge he
  have hk := Quotient.eq.mpr h.connected
  have hx := along_spec ends g ω x
  have hy := along_spec ends g ω y
  rw [hk] at hx
  have heq := ha _ _ (hx.symm.trans (h.trans hy))
  rw [mul_smul, inv_smul_eq_iff] at heq
  change along ends g ω x • a (Quotient.mk (links ends ω) x) =
    g e • along ends g ω y • a (Quotient.mk (links ends ω) y)
  rw [hk, ← heq, mul_smul]

variable (ends g ω C)

/-- A bijection, including configurations with no compatible colouring. -/
def colouring :
    {c : V → C // compatible ends g ω c} ≃
      {a : Quotient (links ends ω) → C // ∀ k, fixed ends g ω k (a k)} where
  toFun c := ⟨fun k => c.val k.out, fun _ _ hp => (hp.apply c.property).symm⟩
  invFun a := ⟨extend ends g ω a.val, compatible_extend a.property⟩
  left_inv c := Subtype.ext (funext fun x => ((along_spec ends g ω x).apply c.property).symm)
  right_inv a := Subtype.ext (funext fun k => by
    change along ends g ω k.out • a.val (Quotient.mk (links ends ω) k.out) = a.val k
    have h := along_spec ends g ω k.out
    rw [Quotient.out_eq] at h ⊢
    exact a.property k _ h)

end Walk

end Quench.FK
