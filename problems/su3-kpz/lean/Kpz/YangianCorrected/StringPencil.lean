import Kpz.YangianCorrected.SlotPencil

/-!
# Formal equation for a string of doublet factors

Each factor acts on one auxiliary spin and the physical interval. The
centred shifts determine how their product acts on the ordered auxiliary spins.
-/

noncomputable section
namespace Kpz.Yangian.Corrected.Symmetric

open PowerSeries Fundamental Kpz.Lax

variable {s : ℕ} {A B : Type} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
variable {q j : Triple A} {M : ℕ → Block A}


open Fundamental.Braid Finset
namespace Slots
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R : Slots A B s}

def stringSpin (R : Slots A B s) (l : List (Fin s)) : Triple B :=
  (l.map R.point).sum

def stringLevel (R : Slots A B s) : List (Fin s) → Triple B
  | [] => 0
  | i::l => R.displacement i + R.stringLevel l + twist (R.stringSpin l) (R.point i)

def stringProduct (R : Slots A B s) (M : ℕ → Block A) (l : List (Fin s)) :=
  (l.map fun i => R.factor M i (label i)).prod

lemma spin_cons (R : Slots A B s) (i : Fin s) (l : List (Fin s)) :
    R.stringSpin (i::l) = R.point i + R.stringSpin l := by
  simp [stringSpin]

lemma off_string (R : Slots A B s) {l : List (Fin s)} {i : Fin s}
    (hi : i ∉ l) (M : ℕ → Block A) :
    Stable (R.stringSpin l) (R.factor M i (label i)) ∧
    Stable (R.stringLevel l) (R.factor M i (label i)) := by
  induction l with
  | nil => exact ⟨stable_zero _,stable_zero _⟩
  | cons k l ih =>
    have h := (not_or.mp (mt List.mem_cons.mpr hi))
    obtain ⟨hx,hy⟩ := ih h.2
    have he := R.off h.1 (label i) M
    rw [spin_cons,stringLevel]
    exact ⟨he.add hx,((he.scale _).add hy).add (hx.twists he)⟩

lemma string_off (R : Slots A B s) {l : List (Fin s)} {i : Fin s}
    (hi : i ∉ l) (M : ℕ → Block A) :
    Stable (R.point i) (R.stringProduct M l) := by
  induction l with
  | nil => exact fun _ => Commute.one_right _
  | cons k l ih =>
    have h := (not_or.mp (mt List.mem_cons.mpr hi))
    exact fun a => (R.off (Ne.symm h.1) (label k) M a).mul_right (ih h.2 a)

lemma string_runs (R : Slots A B s) (hm : Solution q j M) (hs : 0 < s)
    {l : List (Fin s)} (hl : l.Nodup) :
    Runs (R.stringSpin l) (R.stringLevel l) (R.baseSpin q) (R.baseSpin j) (slope s)
      (R.stringProduct M l) := by
  induction l with
  | nil => exact empty_line _ _ _
  | cons i l ih =>
    obtain ⟨hi,hu⟩ := List.nodup_cons.mp hl
    have ⟨hx,hy⟩ := R.off_string hi M
    have hz := R.string_off hi M
    rw [spin_cons,stringLevel]
    exact concatenate (R.factor_runs hm hs i) (ih hu) (R.point_apart i q)
      hx hy hz (hz.scale _)

lemma full_string_spin (R : Slots A B s) (a : Axis) :
    R.stringSpin (List.finRange s) a = ∑ i, R.point i a := by
  rw [stringSpin,← List.ofFn_eq_map,List.sum_ofFn,Finset.sum_apply]

end Slots
end Kpz.Yangian.Corrected.Symmetric

