import Kpz.ThermalCurrent.Insertion

/-!
# The three possible positions of a cut around a marked bond

The left interval is erased by trace preservation. To the right,
there is a single scalar factor on the remaining interval. The only
other case has both observations inside the same marked interval.
-/

noncomputable section

open Matrix Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Kpz.ThermalState.Block

variable [NeZero d] [Nonempty α] {η : Bond d} {β : ℝ}
  {R : Gate α d} {Q : Matrix α α ℂ} {v : Fin N → ℝ}

variable {l m r j : ℕ}

namespace Insertion

variable (O : Insertion d) (B : SpinInput η V v A R) (β : ℝ)
    {a : ℤ} {b : Mark}

theorem segment_eq (η : Bond d) (β : ℝ) (b : Mark) :
    Mark.segment η β b =
      ⟨Mark.width b,Mark.matrix η β b,Mark.nonnegative η β b,Mark.normalized η β b⟩ := by
  have e (P : Segment d) (j : ℕ) (h : P.len = j)
      (hp : 0 ≤ P.atLength j) (hn : ntr (P.atLength j) = 1) :
      P = ⟨j,P.atLength j,hp,hn⟩ := by
    subst j
    simp only [Segment.atLength,dite_true]
  exact e _ _ (Mark.length η β b) _ _

include B

theorem remaining (hr : Mark.right b ≤ r)
    (ha : -(Mark.left b:ℤ) ≤ a) (hb : a ≤ (r:ℤ)+1) :
    O.test R (A.act v) (Mark.left b) a (Mark.width b + (r-Mark.right b))
      (tensor (Mark.matrix η β b) (freeState η β (r-Mark.right b))) =
      Mark.response η β (transmission R (A.act v))
        (O.full η β R (A.act v)) (O.early η β R (A.act v)) r b a := by
  rw [test, O.local_front R _ (Mark.bounds b)]
  rcases lt_or_ge a (Mark.endpoint b) with h | h
  · rw [Mark.response_early _ _ _ _ _ _ _ _ ha h,
      probe_past _ _ _ _ (freeState_normalized η β _) (by
        unfold Mark.width
        unfold Mark.endpoint at h
        omega)]
    rfl
  · have hk : (a-Mark.endpoint b).toNat ≤ r-Mark.right b := by
      unfold Mark.endpoint at *
      omega
    have hx : ((Mark.left b:ℤ)+1+a).toNat = Mark.width b + (a-Mark.endpoint b).toNat := by
      unfold Mark.width
      unfold Mark.endpoint at *
      omega
    rw [Mark.response_after _ _ _ _ _ _ _ _ h, hx,
      B.after _ _ (free_invariant B.bond B.inv β _) hk]
    rfl

theorem ambient (hl : Mark.left b ≤ l) (hr : Mark.right b ≤ r)
    (ha : O.allows a) (hb : a ≤ (r:ℤ)+1) :
    O.test R (A.act v) l a (Mark.ambient η β l r b).len (Mark.ambient η β l r b).mat =
      Mark.response η β (transmission R (A.act v))
        (O.full η β R (A.act v)) (O.early η β R (A.act v)) r b a := by
  unfold Mark.ambient
  rw [segment_eq]
  change O.test R (A.act v) l a
    ((l-Mark.left b)+(Mark.width b+(r-Mark.right b)))
    (tensor (freeState η β (l-Mark.left b))
      (tensor (Mark.matrix η β b) (freeState η β (r-Mark.right b)))) = _
  have he : l - Mark.left b + Mark.left b = l := Nat.sub_add_cancel hl
  have hm := free_invariant B.bond B.inv β (l-Mark.left b)
  have hn := freeState_normalized η β (l-Mark.left b)
  have h₁ : Mark.left b + 2 ≤ Mark.width b + (r-Mark.right b) :=
    (Mark.bounds b).trans (Nat.le_add_right _ _)
  rcases lt_or_ge a (-(Mark.left b:ℤ)) with h | h
  · rw [Mark.response_before _ _ _ _ _ _ _ _ h]
    have e := O.before B.rot B.sec hm hn
      (tensor (Mark.matrix η β b) (freeState η β (r-Mark.right b))) h₁ (A.ntr_act v) ha h
    rwa [he] at e
  · have h₂ : (Mark.left b:ℤ)+1+a ≤ ((Mark.width b+(r-Mark.right b):ℕ):ℤ) := by
      unfold Mark.width
      omega
    have e := O.erase (Q := A.act v) B.rot B.sec hm hn
      (tensor (Mark.matrix η β b) (freeState η β (r-Mark.right b))) h₁ h h₂
    rw [he] at e
    exact e.trans (O.remaining B β hr h hb)

end Insertion

end Kpz.ThermalCurrent
