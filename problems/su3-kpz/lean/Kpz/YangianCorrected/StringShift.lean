import Kpz.YangianCorrected.StringPencil

/-!
# Cancellation of the internal evaluation shift

On a suffix starting with position n the centred parameters and the
ordered cross term leave exactly minus n times the remaining spin.
Their sum therefore vanishes for the complete auxiliary string.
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

namespace Projects
variable {E : B} (h : R.Projects E)
include h

lemma string_twist {i : Fin s} {l : List (Fin s)} (hi : i ∉ l) (a : Axis) :
    twist (R.stringSpin l) (R.point i) a * E =
      R.stringSpin l a * E - (l.length:ℂ) • (R.point i a * E) := by
  induction l with
  | nil =>
    have hz : R.stringSpin [] = 0 := rfl
    rw [hz]
    cases a <;> simp [twist]
  | cons k l ih =>
    have he := not_or.mp (mt List.mem_cons.mpr hi)
    rw [spin_cons,twist_add_left,Pi.add_apply,add_mul,h.point_twist he.1,
      ih he.2,Pi.add_apply,List.length_cons,Nat.cast_add_one,add_smul,one_smul,sub_mul,add_mul]
    abel

lemma suffix_shift (n : ℕ) (hn : n ≤ s) (a : Axis) :
    R.stringLevel ((List.finRange s).drop n) a * E =
      (-(n:ℂ)) • (R.stringSpin ((List.finRange s).drop n) a * E) := by
  induction hn using Nat.decreasingInduction with
  | self =>
    have he : (List.finRange s).drop s = [] := List.drop_eq_nil_of_le (by simp)
    rw [he,stringLevel,stringSpin]
    simp
  | of_succ n hn ih =>
    let i : Fin s := ⟨n,hn⟩
    let l := (List.finRange s).drop (n+1)
    have hd : (List.finRange s).drop n = i::l := by
      rw [List.drop_eq_getElem_cons (by simpa using hn),List.getElem_finRange]
      congr 1
    have hu : ((List.finRange s).drop n).Nodup := by
      have hh : (((List.finRange s).take n) ++ (List.finRange s).drop n).Nodup := by
        rw [List.take_append_drop]; exact List.nodup_finRange s
      exact (List.nodup_append.mp hh).2.1
    rw [hd] at hu ⊢
    have hl : (l.length:ℂ) = (s:ℂ) - ((n:ℂ)+1) := by
      rw [show l.length = s - (n+1) by simp [l],Nat.cast_sub hn,Nat.cast_add_one]
    rw [stringLevel,Pi.add_apply,Pi.add_apply,add_mul,add_mul,string_twist h
      (List.nodup_cons.mp hu).1,hl,ih,spin_cons,Pi.add_apply,add_mul,
      displacement,Pi.smul_apply,smul_mul_assoc,label,Nat.cast_add_one]
    change ((-2:ℂ)*((n:ℂ)+(1-(s:ℂ))/2)) • _ + _ + _ = _
    module

theorem level_zero (a : Axis) : R.stringLevel (List.finRange s) a * E = 0 := by
  simpa using h.suffix_shift 0 (Nat.zero_le s) a

end Projects

end Slots
end Kpz.Yangian.Corrected.Symmetric

