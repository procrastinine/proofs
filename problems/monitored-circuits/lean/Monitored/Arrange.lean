module

public import Monitored.Layout
public import Monitored.Coverage
public import Mathlib.Logic.Equiv.Fintype

/-!
# Extending a random matching to a layout
-/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped Kronecker

namespace Monitored.Exclusion

variable {I E α : Type*} [DecidableEq I] (A : E → Bool → I)

def ends (e : E) : Finset I := {A e false,A e true}

abbrev kept (x : Bonds.Sample E) (e : E) := Retain (touch (ends A)) x e

instance keptDec (x : Bonds.Sample E) : DecidablePred (kept A x) := Classical.decPred _

theorem ends_card (h : ∀ e, A e false ≠ A e true) (e : E) : (ends A e).card = 2 := by
  simp [ends,h e]

theorem inEnds (e : E) (z : Bool) : A e z ∈ ends A e := by
  cases z <;> simp [ends]

theorem ends_inj (h : ∀ e, A e false ≠ A e true) (x : Bonds.Sample E) :
    Function.Injective (fun p : {e // kept A x e} × Bool => A p.1.val p.2) := by
  rintro ⟨e,b⟩ ⟨f,c⟩ he
  change A e.val b = A f.val c at he
  have hm := inEnds A f.val c
  rw [← he] at hm
  have h' : e = f := Subtype.ext (disjoint _ x (inEnds A e.val b) hm e.property f.property)
  subst f
  have hn := h e.val
  cases b <;> cases c <;> simp_all

variable [Fintype E] [Fintype I] [Fintype α]

theorem arrange (h : ∀ e, A e false ≠ A e true) (x : Bonds.Sample E)
    (hn : Fintype.card α * 2 = Fintype.card I) :
    ∃ (σ : Layout α I) (L : {e // kept A x e} ↪ α),
      ∀ e b, σ (L e,b) = A e.val b := by
  let p := fun z : {e // kept A x e} × Bool => A z.1.val z.2
  have hle := Fintype.card_le_of_injective p (ends_inj A h x)
  rw [Fintype.card_prod,Fintype.card_bool,← hn] at hle
  obtain ⟨L⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card {e // kept A x e} ≤ Fintype.card α by omega)
  let ι := Fintype.equivOfCardEq
    (show Fintype.card (α × Bool) = Fintype.card I by simpa using hn)
  let q := fun z : {e // kept A x e} × Bool => ι (L z.1,z.2)
  have hq : Function.Injective q := by
    rintro ⟨e,b⟩ ⟨f,c⟩ he
    simpa [q] using he
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair q p hq (ends_inj A h x)
  exact ⟨ι.trans σ,L,fun e b => hσ (e,b)⟩

omit [Fintype I] in
theorem kept_sum (x : Bonds.Sample E) (f : E → ℝ) :
    ∑ e : {e // kept A x e}, f e.val =
      ∑ e, active (touch (ends A)) x e * f e := by
  rw [← sum_subtype (univ.filter (kept A x)) (fun e => by simp) f, sum_filter]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : kept A x e
  · rw [ite_eq_left h, show active (touch (ends A)) x e = 1 from flag_true h,one_mul]
  · rw [ite_eq_right h, show active (touch (ends A)) x e = 0 from flag_false h,zero_mul]

end Monitored.Exclusion
