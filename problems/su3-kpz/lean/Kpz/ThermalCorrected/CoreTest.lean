import Kpz.ThermalCorrected.ChargeSplit
import Kpz.ThermalCorrected.MarkedSum
import Kpz.ThermalCorrected.MarginValue
import Kpz.ThermalCorrected.PairCore

/-!
# Overlaps of a current in a long chain

In the state of a long chain with four fixed cells around a current, the
overlap of the current with the total spin or with the corrected charge
of the chain equals the overlap inside the four cells.
-/

noncomputable section

namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian
open Kpz.Yangian.Corrected.Window Kpz.ThermalState.Block Renewal
open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n a b y z l k m i N r : ℕ} [NeZero d] {S : Cartesian (One d)}
  {η : Bond d} {β : ℝ} {Θ : Scale (Z η β)} {M : Obs d 2} {w v : ℝ}

/-- The interval from l to k contains the one from a to b or avoids it. -/
def Clear (a b l k : ℕ) : Prop := (l ≤ a ∧ b ≤ k) ∨ k ≤ a ∨ b ≤ l

/-- A density that commutes with its own spin commutes with every clear interval. -/
lemma clear_commute {A : Obs d n} (hA : Weighted a b w A)
    (hs : ∀ i, Commute A (spinOn S n a b i)) (hab : a ≤ b) (h : Clear a b l k) (i : Fin 3) :
    Commute A (spinOn S n l k i) := by
  have h₁ (l k : ℕ) (hk : k ≤ a) : Commute A (spinOn S n l k i) :=
    (commute_separate (p:=a) ((spinOn_avoid l k i).mono fun _ h => .inr (hk.trans h))
      hA.left).symm
  have h₂ (l k : ℕ) (hl : b ≤ l) : Commute A (spinOn S n l k i) :=
    commute_separate (p:=b) hA.right ((spinOn_avoid l k i).mono fun _ h => .inl (h.trans_le hl))
  rcases h with ⟨hl,hk⟩|hk|hl
  · rw [spinOn_split (hl.trans hab) hk,spinOn_split hl hab]
    exact ((h₁ l a le_rfl).add_right (hs i)).add_right (h₂ b k le_rfl)
  · exact h₁ l k hk
  · exact h₂ l k hl

lemma cell_clear (hc : ∀ i, η.Conserves (S i)) (x : Cell m) (hn : a+Cell.size x ≤ n)
    (h : Clear a (a+Cell.size x) l k) (i : Fin 3) :
    Commute (cellAt η β n a x) (spinOn S n l k i) :=
  clear_commute (cellAt_weighted η β hn) (run_spin hc β hn) (Nat.le_add_right ..) h i

/-- Four fixed cells with free intervals on both sides. -/
def framed (Θ : Scale (Z η β)) (n y : ℕ) (k : Core m) : Obs d n :=
  selected η β Θ m n 0 y * (stringAt η β n y (Core.cells k) *
    free η β Θ n (y+Core.size k) (n-(y+Core.size k)))

section Framed
variable {x : Core m} (hn : y+Core.size x ≤ n)
include hn

lemma framed_clear (hc : ∀ i, η.Conserves (S i))
    (h₀ : Clear 0 y l k) (h₁ : Clear y (y+Cell.size x.1) l k)
    (h₂ : Clear (y+Cell.size x.1) (y+Cell.size x.1+Cell.size x.2.1.1) l k)
    (h₃ : Clear (y+Cell.size x.1+Cell.size x.2.1.1)
      (y+Cell.size x.1+Cell.size x.2.1.1+Cell.size x.2.2.1) l k)
    (h₄ : Clear (y+Cell.size x.1+Cell.size x.2.1.1+Cell.size x.2.2.1) (y+Core.size x) l k)
    (h₅ : Clear (y+Core.size x) n l k) (i : Fin 3) :
    Commute (framed Θ n y x) (spinOn S n l k i) := by
  have hs := Core.size_four x
  have e₀ : Commute (selected η β Θ m n 0 y) (spinOn S n l k i) := by
    have h := selected_weighted (m:=m) (n:=n) (a:=0) (k:=y) η β Θ (by omega)
    have h' := selected_spin (m:=m) (n:=n) (a:=0) (k:=y) hc β Θ (by omega)
    simp only [Nat.zero_add] at h h'
    exact clear_commute h h' (Nat.zero_le _) h₀ i
  have e₅ : Commute (free η β Θ n (y+Core.size x) (n-(y+Core.size x))) (spinOn S n l k i) := by
    have h := free_weighted (n:=n) (a:=y+Core.size x) (k:=n-(y+Core.size x)) η β Θ (by omega)
    have h' := free_spin (n:=n) (a:=y+Core.size x) (k:=n-(y+Core.size x)) hc β Θ (by omega)
    rw [show y+Core.size x+(n-(y+Core.size x)) = n by omega] at h h'
    exact clear_commute h h' hn h₅ i
  have e₄ := cell_clear (β:=β) (n:=n) (l:=l) (k:=k)
    (a:=y+Cell.size x.1+Cell.size x.2.1.1+Cell.size x.2.2.1) hc x.2.2.2 (by omega) (by
      rwa [show y+Cell.size x.1+Cell.size x.2.1.1+Cell.size x.2.2.1+Cell.size x.2.2.2 =
        y+Core.size x by omega]) i
  refine e₀.mul_left (Commute.mul_left ?_ e₅)
  exact (cell_clear hc x.1 (by omega) h₁ i).mul_left ((cell_clear hc x.2.1.1 (by omega) h₂ i).mul_left
    ((cell_clear hc x.2.2.1 (by omega) h₃ i).mul_left (e₄.mul_left (Commute.one_left _))))

/-- An operator inside the four cells does not see the free intervals. -/
lemma framed_inside (J X : Obs d (Core.size x)) :
    symTest (framed Θ n y x) (padL d 0 n y (Core.size x) J) (padL d 0 n y (Core.size x) X) =
      ((Cell.cutMass (law η β Θ) m y * (law η β Θ).u (n-(y+Core.size x)) : ℝ) : ℂ) *
        symTest (stringAt η β (Core.size x) 0 (Core.cells x)) J X := by
  have h₀ := selected_weighted (m:=m) (n:=n) (a:=0) (k:=y) η β Θ (by omega)
  rw [Nat.zero_add] at h₀
  have h₅ := free_weighted (n:=n) (a:=y+Core.size x) (k:=n-(y+Core.size x)) η β Θ (by omega)
  have hB : stringAt η β n y (Core.cells x) =
      padL d 0 n y (Core.size x) (stringAt η β (Core.size x) 0 (Core.cells x)) := by
    have h := string_shift (η:=η) (β:=β) (n:=n) (o:=y) (k:=Core.size x) (a:=0)
      (t:=Core.cells x) hn (by rw [Nat.zero_add]; exact le_rfl)
    rw [Nat.add_zero] at h
    exact h.symm
  have h (V : Obs d (Core.size x)) : ntr (framed Θ n y x * padL d 0 n y (Core.size x) V) =
      ((Cell.cutMass (law η β Θ) m y * (law η β Θ).u (n-(y+Core.size x)) : ℝ) : ℂ) *
        ntr (stringAt η β (Core.size x) 0 (Core.cells x) * V) := by
    have hV : Before (y+Core.size x) (padL d 0 n y (Core.size x) V) := pad_before _
    rw [framed,hB,Matrix.mul_assoc,Matrix.mul_assoc,← (commute_separate hV h₅.left).eq,
      ← Matrix.mul_assoc (padL d 0 n y _ _) (padL d 0 n y _ V),← padL_mul hn,
      ntr_separate h₀.right ((pad_after _).mul (h₅.left.weaken (Nat.le_add_right ..))),
      ntr_separate (pad_before _) h₅.left,h₀.mass,h₅.mass,ntr_pad hn]
    push_cast
    ring
  rw [symTest_eq,symTest_eq,← padL_mul hn,← padL_mul hn,h,h]
  ring

/-- The current inside the four cells commutes with every spin that avoids it. -/
lemma current_clear (M : Obs d 2) {i : ℕ} (h : k ≤ i ∨ i+2 ≤ l) (a : Fin 3) :
    Commute (padL d 0 n i 2 M) (spinOn S n l k a) := by
  rcases h with h|h
  · exact (commute_separate (p:=i) ((spinOn_avoid l k a).mono fun _ h' => .inr (h.trans h'))
      (pad_after M)).symm
  · exact commute_separate (p:=i+2) (pad_before M)
      ((spinOn_avoid l k a).mono fun _ h' => .inl (h'.trans_le h))

end Framed

lemma alone_size (x : Core m) : Margin.size (Margin.alone x) = Core.size x := by
  simp [Margin.size_eq,Margin.alone,duration]

lemma alone_site (x : Core m) : Margin.site (Margin.alone x) = Core.site x := by
  simp [Margin.site,Margin.alone,duration]

/-- Test of an operator on the four cells. -/
def coreTest (η : Bond d) (β : ℝ) (M : Obs d 2) (x : Core m) (X : Obs d (Core.size x)) : ℂ :=
  symTest (stringAt η β (Core.size x) 0 (Core.cells x)) (padL d 0 (Core.size x) (Core.site x) 2 M) X

section Reduction
variable {x : Core m} (hn : y+Core.size x ≤ n) (hc : ∀ i, η.Conserves (S i))
include hn hc

lemma framed_local (X : Obs d (Core.size x)) :
    symTest (framed Θ n y x) (padL d 0 n (y+Core.site x) 2 M) (padL d 0 n y (Core.size x) X) =
      ((Cell.cutMass (law η β Θ) m y * (law η β Θ).u (n-(y+Core.size x)) : ℝ) : ℂ) *
        coreTest η β M x X := by
  have h := framed_inside (η:=η) (β:=β) (Θ:=Θ) hn (padL d 0 (Core.size x) (Core.site x) 2 M) X
  rwa [pad_nested hn (by have := Core.right x; omega)] at h

variable {γ : Type} [Fintype γ] [DecidableEq γ]

/-- The total spin of the chain can be replaced by the spin of the four cells. -/
theorem framed_spin (Y : Pattern S γ) :
    symTest (framed Θ n y x) (padL d 0 n (y+Core.site x) 2 M) (spinOn S n 0 n 2) =
      ((Cell.cutMass (law η β Θ) m y * (law η β Θ).u (n-(y+Core.size x)) : ℝ) : ℂ) *
        coreTest η β M x (spinOn S (Core.size x) 0 (Core.size x) 2) := by
  have hr := Core.right x
  have hs := Core.size_four x
  have h := spin_middle (F:=Y.family n) (P:=framed Θ n y x)
    (J:=padL d 0 n (y+Core.site x) 2 M) (l:=0) (y:=y) (z:=y+Core.size x) (n:=n)
    (fun a => by
      change Commute _ (Q (Pattern.spinAt S n) _ _ a)
      rw [Pattern.sum_spin]
      refine framed_clear hn hc ?_ ?_ ?_ ?_ ?_ ?_ a <;> unfold Clear <;> omega)
    (fun a => by
      change Commute _ (Q (Pattern.spinAt S n) _ _ a)
      rw [Pattern.sum_spin]
      exact current_clear hn M (.inl (Nat.le_add_right ..)) a)
    (fun a => by
      change Commute _ (Q (Pattern.spinAt S n) _ _ a)
      rw [Pattern.sum_spin]
      refine framed_clear hn hc ?_ ?_ ?_ ?_ ?_ ?_ a <;> unfold Clear <;> omega)
    (fun a => by
      change Commute _ (Q (Pattern.spinAt S n) _ _ a)
      rw [Pattern.sum_spin]
      exact current_clear hn M (.inr (by omega)) a)
    (Nat.zero_le _) (Nat.le_add_right ..) hn
  change symTest _ _ (Q (Pattern.spinAt S n) 0 n 2) =
    symTest _ _ (Q (Pattern.spinAt S n) y (y+Core.size x) 2) at h
  rw [Pattern.sum_spin,Pattern.sum_spin] at h
  have hp := spinOn_shift (S:=S) (n:=n) (o:=y) (k:=Core.size x) (a:=0) (b:=Core.size x) hn le_rfl
    (Nat.zero_le _) 2
  rw [Nat.add_zero] at hp
  rw [h,← hp,framed_local hn hc]

/-- The corrected charge of the chain can be replaced by the one of the four cells. -/
theorem framed_charge (Y : Pattern S γ) (hw : ∀ c, Y.width c ≤ r) (hr₀ : r ≤ m+1) :
    symTest (framed Θ n y x) (padL d 0 n (y+Core.site x) 2 M)
        ((Y.family n).corrected (Y.inside n) 0 n 2) =
      ((Cell.cutMass (law η β Θ) m y * (law η β Θ).u (n-(y+Core.size x)) : ℝ) : ℂ) *
        coreTest η β M x ((Y.family (Core.size x)).corrected (Y.inside (Core.size x))
          0 (Core.size x) 2) := by
  have hr := Core.right x
  have hs := Core.size_four x
  have hl : Core.site x = Cell.size x.1 + x.2.1.2.val := rfl
  have hi := x.2.1.2.isLt
  have l₀ := Cell.lower x.1
  have l₂ := Cell.lower x.2.2.1
  have l₃ := Cell.lower x.2.2.2
  have hq (l k : ℕ) (a : Fin 3) : Q (Y.family n).S l k a = spinOn S n l k a := by
    change Q (Pattern.spinAt S n) _ _ a = _
    rw [Pattern.sum_spin]
  have hwd : ∀ i ∈ Y.inside n, (Y.family n).hi i - (Y.family n).lo i ≤ r := fun i _ => by
    change i.2+Y.width i.1-i.2 ≤ r
    have := hw i.1
    omega
  have h₁ := cut_left (F:=Y.family n) (P:=framed Θ n y x) (t:=Y.inside n)
    (J:=padL d 0 n (y+Core.site x) 2 M) (l:=0) (y:=y) (n:=n) (u:=y+Cell.size x.1) hwd
    (fun a => by
      rw [hq]
      refine framed_clear hn hc ?_ ?_ ?_ ?_ ?_ ?_ a <;> unfold Clear <;> omega)
    (fun a => by
      rw [hq]
      exact current_clear hn M (.inl (Nat.le_add_right ..)) a)
    (by
      rw [hq]
      refine framed_clear hn hc ?_ ?_ ?_ ?_ ?_ ?_ 0 <;> unfold Clear <;> omega)
    (by
      rw [hq]
      exact current_clear hn M (.inl (by omega)) 0)
    (Nat.zero_le _) (by omega) (by omega)
  have h₂ := cut_right (F:=Y.family n) (P:=framed Θ n y x) (t:=Y.inside n)
    (J:=padL d 0 n (y+Core.site x) 2 M) (l:=y) (z:=y+Core.size x) (n:=n)
    (v:=y+Cell.size x.1+Cell.size x.2.1.1+Cell.size x.2.2.1) hwd
    (fun a => by
      rw [hq]
      refine framed_clear hn hc ?_ ?_ ?_ ?_ ?_ ?_ a <;> unfold Clear <;> omega)
    (fun a => by
      rw [hq]
      exact current_clear hn M (.inr (by omega)) a)
    (by
      rw [hq]
      refine framed_clear hn hc ?_ ?_ ?_ ?_ ?_ ?_ 0 <;> unfold Clear <;> omega)
    (by
      rw [hq]
      exact current_clear hn M (.inr (by omega)) 0)
    (Nat.le_add_right ..) hn (by omega)
  have hp := (Y.matching (o:=y) (n:=n) (k:=Core.size x) (x:=0) (y:=Core.size x) hn
    (Nat.zero_le _) le_rfl).charge 2
  change padL d 0 n y (Core.size x) _ = _ at hp
  rw [Nat.add_zero] at hp
  rw [h₁,h₂,← hp,framed_local hn hc]

end Reduction

end Kpz.ThermalTransport.FiniteRow.SpinMoment
