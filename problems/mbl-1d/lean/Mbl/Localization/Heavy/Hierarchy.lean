module

public import Mbl.Localization.Heavy.Circuit
public import Mbl.Localization.Heavy.Controlled

/-!
# Nested gates with boundary controls

A gate has a nonempty active set, which may be changed, and a possibly
larger support, which it can read. In a hierarchy two gates are nested
in both sets or have disjoint active sets and can share only controls.
The order in which nested gates act is arbitrary.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Heavy

open Matrix Finset Mbl.Memory Mbl.Memory.ProductSystem Mbl.Memory.Ising
open scoped Matrix.Norms.L2Operator ComplexConjugate Topology


open Circuit

variable {I : Type*} [DecidableEq I] [Fintype I]
    {σ : I → Type*} [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)]

/-- A local unitary with explicitly recorded diagonal control spins. -/
structure Gate (σ : I → Type*) [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)] where
  active : Finset I
  support : Finset I
  op : Op σ
  nonempty : active.Nonempty
  within : active ⊆ support
  controlled : Controlled active support op
  unit : op ∈ unitary (Op σ)

namespace Gate

def Below (x y : Gate σ) : Prop := x.active ⊆ y.active ∧ x.support ⊆ y.support

def Apart (x y : Gate σ) : Prop :=
  Disjoint x.active y.support ∧ Disjoint y.active x.support

variable {x y z : Gate σ}

lemma below_refl (x : Gate σ) : Below x x := ⟨Subset.refl _,Subset.refl _⟩

lemma Below.trans (h : Below x y) (k : Below y z) : Below x z :=
  ⟨h.1.trans k.1,h.2.trans k.2⟩

lemma Below.overlap (h : Below x y) (k : Below x z) : ¬ Apart y z := by
  obtain ⟨i,hi⟩ := x.nonempty
  exact fun ha => disjoint_left.mp ha.1 (h.1 hi) (k.2 (x.within hi))

lemma Apart.commute (h : Apart x y) : Commute x.op y.op :=
  x.controlled.commute y.controlled x.within h.1 h.2

end Gate

/-- The nesting condition on the original gates and on every sublist. -/
def Hierarchy (l : List (Gate σ)) : Prop :=
  ∀ x ∈ l, ∀ y ∈ l, x.Below y ∨ y.Below x ∨ x.Apart y

namespace Hierarchy

variable {l : List (Gate σ)} {p : Finset I → Prop} {x y : Gate σ}

/-- A gate belongs to the selected group if it lies under a selected
ancestor, including the gate itself. -/
def selected (l : List (Gate σ)) (p : Finset I → Prop) (x : Gate σ) : Prop :=
  ∃ y ∈ l, p y.support ∧ x.Below y

lemma self_selected (hx : x ∈ l) (hp : p x.support) : selected l p x :=
  ⟨x,hx,hp,x.below_refl⟩

lemma retain_hierarchy (h : Hierarchy l) (keep : Gate σ → Prop) :
    Hierarchy (retain keep l) :=
  fun x hx y hy => h x (mem_retain.mp hx).1 y (mem_retain.mp hy).1

/-- A selected gate and an unselected one can meet only through
unchanged controls. -/
theorem separate (h : Hierarchy l) (hp : Monotone p)
    (hx : x ∈ l) (hy : y ∈ l) (ha : selected l p x) (hb : ¬ selected l p y) :
    x.Apart y := by
  obtain ⟨z,hz,hp',hxz⟩ := ha
  rcases h x hx y hy with hxy | hyx | hxy
  · rcases h z hz y hy with hzy | hyz | hzy
    · exact (hb (self_selected hy (hp hzy.2 hp'))).elim
    · exact (hb ⟨z,hz,hp',hyz⟩).elim
    · exact (hxz.overlap hxy hzy).elim
  · exact (hb ⟨z,hz,hp',hyx.trans hxz⟩).elim
  · exact hxy

/-- All gates below a selected ancestor stay inside its support. -/
lemma selected_support {S : Finset I}
    (hs : ∀ x ∈ l, p x.support → x.support ⊆ S)
    (ha : selected l p x) : x.support ⊆ S := by
  obtain ⟨y,hy,hp,hxy⟩ := ha
  exact hxy.2.trans (hs y hy hp)

lemma product_supported {S : Finset I} (h : ∀ x ∈ l, x.support ⊆ S) :
    OnSites S (product Gate.op l) := by
  induction l with
  | nil => exact supported_one _
  | cons x l ih =>
    exact (x.controlled.toOnSites.mono (h _ (List.mem_cons_self ..))).mul
      (ih (fun y hy => h _ (List.mem_cons_of_mem x hy)))

/-- Both orders of the two groups give the original product, retaining
the order of the gates within each group. -/
theorem factors (h : Hierarchy l) (hp : Monotone p) :
    let a := product Gate.op (retain (selected l p) l)
    let b := product Gate.op (retain (fun x => ¬ selected l p x) l)
    product Gate.op l = a*b ∧ product Gate.op l = b*a := by
  refine ⟨regroup l (selected l p) (fun _ hx _ hy ha hb =>
    (h.separate hp hx hy ha hb).commute), ?_⟩
  have hr := regroup (f := Gate.op) l (fun x => ¬ selected l p x) fun _ hx _ hy ha hb =>
    (h.separate hp hy hx (not_not.mp hb) ha).commute.symm
  simpa only [not_not] using hr

end Hierarchy

end Mbl.Localization.Heavy
