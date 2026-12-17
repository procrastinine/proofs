import Kpz.ThermalCurrent.VertexShiftInvariant

/-!
# A translated local cut eventually lies on one side
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
open Filter Topology

namespace Kpz.ThermalTransport

variable {d n k l s r t : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d} [NeZero d] {η : Bond d} {β : ℝ}

namespace Auxiliary


variable {A : CutSeries α d}

def shiftSide (b : Bool) (R : Gate α d) (A : CutSeries α d) (j : ℕ) : CutSeries α d :=
  (if b then nextCut R else prevCut R)^[j] A

abbrev shiftCut (R : Gate α d) (A : CutSeries α d) (j : ℕ) := shiftSide true R A j

lemma shiftSide_add (b : Bool) (R : Gate α d) (A : CutSeries α d) (i j : ℕ) :
    shiftSide b R A (i+j) = shiftSide b R (shiftSide b R A j) i :=
  Function.iterate_add_apply _ _ _ _

lemma shiftSide_cancel (R : Gate α d) (A : CutSeries α d) (j : ℕ) :
    shiftSide true R (shiftSide false R A j) j = A :=
  (Function.LeftInverse.iterate (show Function.LeftInverse (nextCut R) (prevCut R)
    from next_prev R) j) A

lemma shiftSide_succ (b : Bool) (R : Gate α d) (A : CutSeries α d) (j : ℕ) :
    shiftSide b R A (j+1) = (if b then nextCut R else prevCut R) (shiftSide b R A j) :=
  Function.iterate_succ_apply' _ _ _

lemma LocalCut.shift (ha : LocalCut A) (b : Bool) (R : Gate α d) (j : ℕ) :
    LocalCut (shiftSide b R A j) := by
  induction j with
  | zero => exact ha
  | succ j ih =>
    rw [shiftSide_succ]
    cases b
    · exact ih.backward R
    · exact ih.forward R

lemma advance_below_cut {X : Joint α d (edges n+1)} (R : Gate α d)
    {j : Fin (edges n+1)} (hj : j.val < n+2)
    (hx : (SU α j).Comm (advanceJoint α d _ X)) :
    (SU α j).Comm (advanceCut R n X) := by
  have h := R.comm_Rg_of_ne (show j ≠ cutIndex n from fun e => (Nat.ne_of_lt hj)
    (congrArg Fin.val e))
  exact site_turn hx h.2

lemma shiftSide_right (ha : LocalCut A) (R : Gate α d)
    (hs : ∀ᶠ n in atTop, Middle n r (A n)) (t : ℕ) :
    ∀ᶠ n in atTop, ∀ i : Fin (edges n+1), i.val < n+2 → i.val+r < n+1+t →
      (SU α i).Comm (shiftSide true R A t n) := by
  induction t with
  | zero =>
    filter_upwards [hs] with n hn i _ hi
    exact hn false i (show i.val < n+1-r by omega)
  | succ t ih =>
    obtain ⟨s,h⟩ := (ha.shift true R t).support
    filter_upwards [ih,h,eventually_ge_atTop s] with n hn ht hs' i hi hr
    rw [shiftSide_succ]
    apply advance_below_cut R hi
    by_cases hz : i.val = 0
    · have he := advance_away (ht true (Fin.last (edges n))
        (show n+1+s+1 ≤ edges n from by unfold edges; omega))
      rw [advance_last,show (0:Fin (edges n+1)) = i from Fin.ext hz.symm] at he
      exact he
    let j : Fin (edges n+1) := ⟨i.val-1,by omega⟩
    have hj : j.val+1 = i.val := Nat.sub_add_cancel (by omega)
    have he := advance_away (hn j (by omega) (by omega))
    rw [advance_at hj] at he
    exact he

lemma shiftSide_left (ha : LocalCut A) (R : Gate α d)
    (hs : ∀ᶠ n in atTop, Middle n r (A n)) (t : ℕ) :
    ∀ᶠ n in atTop, ∀ i : Fin (edges n+1), n+2 ≤ i.val → n+2+r ≤ i.val+t →
      (SU α i).Comm (shiftSide false R A t n) := by
  induction t with
  | zero =>
    filter_upwards [hs] with n hn i _ hi
    exact hn true i (show n+1+r+1 ≤ i.val by omega)
  | succ t ih =>
    obtain ⟨s,h⟩ := (ha.shift false R t).support
    filter_upwards [ih,h,eventually_ge_atTop s] with n hn ht hs' i hi hr
    rw [shiftSide_succ]
    change (SU α i).Comm (retreatCut R n (shiftSide false R A t n))
    apply advance_away_inv
    by_cases hz : i.val = edges n
    · rw [show i = Fin.last (edges n) from Fin.ext hz,advance_last]
      exact site_turn (ht false 0 (show 0 < n+1-s from by omega))
        (R.comm_Rg_of_ne (show (0:Fin (edges n+1)) ≠ cutIndex n from by
          intro e
          have he : 0 = n+2 := congrArg Fin.val e
          omega)).1
    have hv := advance_below i (by omega)
    exact site_turn (hn (i+1) (by omega) (by omega))
      (R.comm_Rg_of_ne (show i+1 ≠ cutIndex n from by
        intro e
        have he : (i+1).val = n+2 := congrArg Fin.val e
        omega)).1

lemma shiftSide_half (ha : LocalCut A) (R : Gate α d) (b : Bool)
    (hs : ∀ᶠ n in atTop, Middle n r (A n)) (ht : r < t) :
    ∀ᶠ n in atTop, Half b (n+2) (shiftSide b R A t n) := by
  cases b
  · filter_upwards [shiftSide_left ha R hs t] with n hn i hi
    have hj : n+2 ≤ i.val := hi
    exact hn i hj (by omega)
  · filter_upwards [shiftSide_right ha R hs t] with n hn i hi
    have hj : i.val < n+2 := hi
    exact hn i hj (by omega)

end Auxiliary
end Kpz.ThermalTransport
