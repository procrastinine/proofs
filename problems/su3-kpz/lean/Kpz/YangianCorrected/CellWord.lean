import Kpz.YangianCorrected.WindowConstruction
import Mathlib.Algebra.BigOperators.Fin

/-!
# Joining independent cells by differences

Each new cell has a join and an internal row. A choice at each
join either omits it or acts by its difference from the identity.
Summing over these choices recovers the original action. A string
of differences also equals the alternating sum over open and
closed joins in the original row.
-/

noncomputable section

namespace Kpz.Yangian.Corrected.CellWord

variable {G A : Type*} [Monoid G] [AddCommGroup A]
variable (ρ : G →* AddMonoid.End A)


def word (w : List (G × G)) := (w.map fun z => z.1 * z.2).prod

def linked (w : List (G × G)) : AddMonoid.End A :=
  (w.map fun z => (ρ z.1 - 1) * ρ z.2).prod

def choose (w : List (G × G)) (b : Fin w.length → Bool) : AddMonoid.End A :=
  match w with
  | [] => 1
  | z::t => (if b 0 then ρ z.1 - 1 else 1) * ρ z.2 * choose t (fun i => b i.succ)

def alternating (w : List (G × G)) (b : Fin w.length → Bool) : AddMonoid.End A :=
  match w with
  | [] => 1
  | z::t => (if b 0 then ρ z.1 else -1) * ρ z.2 * alternating t (fun i => b i.succ)

theorem expansion (w : List (G × G)) :
    ρ (word w) = ∑ b : Fin w.length → Bool, choose ρ w b := by
  induction w with
  | nil => simp [word,choose]
  | cons z w ih =>
    rw [show word (z::w) = z.1*z.2*word w by simp [word],map_mul,map_mul,ih]
    erw [← (Fin.consEquiv (fun _ : Fin (w.length+1) => Bool)).sum_comp (choose ρ (z::w)),Fintype.sum_prod_type,
      Fintype.sum_bool]
    simp only [choose, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ,
      ↓reduceIte, Bool.false_eq_true,← Finset.mul_sum]
    noncomm_ring

theorem differences (w : List (G × G)) :
    linked ρ w = ∑ b : Fin w.length → Bool, alternating ρ w b := by
  induction w with
  | nil => simp [linked,alternating]
  | cons z w ih =>
    rw [show linked ρ (z::w) = (ρ z.1-1)*ρ z.2*linked ρ w by simp [linked],ih]
    erw [← (Fin.consEquiv (fun _ : Fin (w.length+1) => Bool)).sum_comp (alternating ρ (z::w)),Fintype.sum_prod_type,
      Fintype.sum_bool]
    simp only [alternating, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ,
      ↓reduceIte, Bool.false_eq_true,← Finset.mul_sum]
    noncomm_ring

theorem linked_append (v w : List (G × G)) :
    linked ρ (v ++ w) = linked ρ v * linked ρ w := by
  simp [linked]

theorem choose_closed (w : List (G × G)) :
    choose ρ w (fun _ => false) = ρ (w.map Prod.snd).prod := by
  induction w with
  | nil => simp [choose]
  | cons z w ih => simp [choose,ih]

theorem choose_linked (w : List (G × G)) :
    choose ρ w (fun _ => true) = linked ρ w := by
  induction w with
  | nil => simp [choose,linked]
  | cons z w ih =>
    simp only [choose,↓reduceIte,ih,linked,List.map_cons,List.prod_cons]

theorem linked_fixed {w : List (G × G)} (hw : w ≠ []) {x : A}
    (h : ∀ g, ρ g x = x) : linked ρ w x = 0 := by
  induction w with
  | nil => contradiction
  | cons z w ih =>
    rw [show linked ρ (z::w) = (ρ z.1-1)*ρ z.2*linked ρ w by simp [linked]]
    change (ρ z.1 - 1) (ρ z.2 (linked ρ w x)) = 0
    by_cases he : w = []
    · subst w
      change ρ z.1 (ρ z.2 x) - ρ z.2 x = 0
      rw [h,h,sub_self]
    · rw [ih he,map_zero,map_zero]

end Kpz.Yangian.Corrected.CellWord

