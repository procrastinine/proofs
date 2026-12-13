import Gacs.ProtectedGrowth
import Gacs.CrossTorus

/-!
# Propagation from one occupied line on a square torus

Within a pulse one may apply the actual in-place majority update any
number of times. Additional changes are confined to sites that were
zero at the beginning of that pulse. A column of ones then persists,
as do any connected horizontal segments ending on that column.
-/

noncomputable section

open Finset Gacs.Readout Gacs.Readout.Square

namespace Gacs.Growth

variable {m : ℕ} [NeZero m]

abbrev Board (m : ℕ) := Config (Cell m)

inductive Pulse (a : Board m) : Board m → Prop
  | start : Pulse a a
  | ring {b : Board m} (h : Pulse a b) (x : Cell m) : Pulse a (write x b)
  | change {b c : Board m} (h : Pulse a b)
      (allowed : ∀ x, a x = true → c x = b x) : Pulse a c

def column (i : ZMod m) (a : Board m) := ∀ j, a (i,j) = true

def site (i j : ZMod m) (n : ℕ) : Cell m := (i - (n : ZMod m), j)

def segment (i j : ZMod m) (l : ℕ) (a : Board m) :=
  ∀ t < l, a (site i j t) = true

variable {a b : Board m} {i j : ZMod m} {l : ℕ}

theorem Pulse.protect (p : Pulse a b) (hc : column i a) (hs : segment i j l a) :
    column i b ∧ segment i j l b := by
  induction p with
  | start => exact ⟨hc,hs⟩
  | @change b c _ h ih =>
    exact ⟨fun z => (h _ (hc z)).trans (ih.1 z),
      fun t ht => (h _ (hs t ht)).trans (ih.2 t ht)⟩
  | @ring b _ x ih =>
    have save (y : Cell m) (hy : b y = true)
        (h : b (north y) = true ∨ b (east y) = true) : write x b y = true := by
      by_cases he : y = x
      · subst x
        exact (write_same y b).trans (along b true y hy h)
      · exact (write_other he b).trans hy
    have hcol : column i (write x b) :=
      fun z => save _ (ih.1 z) (Or.inl (ih.1 (z+1)))
    refine ⟨hcol, ?_⟩
    intro t ht
    cases t with
    | zero => simpa [site] using hcol j
    | succ t =>
      have he : east (site i j (t+1)) = site i j t := by
        simp [site,east]
        abel
      exact save _ (ih.2 _ ht) (Or.inr (he.symm ▸ ih.2 t (by omega)))

theorem segment.end_point (h : segment i j m a) (x : ZMod m) : a (x,j) = true := by
  have h₁ := h (i-x).val (ZMod.val_lt _)
  simpa [site, ZMod.natCast_zmod_val] using h₁

omit [NeZero m] in
theorem possible (i j : ZMod m) (a : Board m) : ∃ k : ℕ, segment i j (m-k) a := by
  exact ⟨m, fun t ht => False.elim (by omega)⟩

open scoped Classical in
def need (i j : ZMod m) (a : Board m) : ℕ := Nat.find (possible i j a)

omit [NeZero m] in
theorem has_segment (i j : ZMod m) (a : Board m) : segment i j (m-need i j a) a := by
  classical
  exact Nat.find_spec (possible i j a)

omit [NeZero m] in
theorem need_le (h : segment i j (m-l) a) : need i j a ≤ l := by
  classical
  exact Nat.find_min' (possible i j a) h

omit [NeZero m] in
theorem need_size (i j : ZMod m) (a : Board m) : need i j a ≤ m :=
  need_le (fun t ht => False.elim (by omega))

theorem need_zero (h : need i j a = 0) (x : ZMod m) : a (x,j) = true := by
  have hs := has_segment i j a
  rw [h,Nat.sub_zero] at hs
  exact hs.end_point x

theorem Pulse.never_loses (p : Pulse a b) (hc : column i a) (j : ZMod m) :
    need i j b ≤ need i j a := need_le (p.protect hc (has_segment i j a)).2

theorem Pulse.further (p : Pulse a b) (hc : column i a) (h : need i j a ≠ 0)
    (advance : b (site i j (m - need i j a)) = true) : need i j b < need i j a := by
  have ht := (p.protect hc (has_segment i j a)).2
  have he : segment i j (m-(need i j a - 1)) b := by
    intro t hl
    by_cases hd : t < m - need i j a
    · exact ht t hd
    · have hsize := need_size i j a
      rwa [show t = m - need i j a by omega]
  exact lt_of_le_of_lt (need_le he) (by omega)

end Gacs.Growth
