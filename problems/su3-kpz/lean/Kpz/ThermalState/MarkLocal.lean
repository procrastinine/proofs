import Kpz.ThermalState.MarkPairing

/-!
# Which blocks can affect a local insertion

The two-site test is placed at a chosen offset inside a segment. For
a total spin, or for an ordered charge paired with a centered test,
the preceding and following invariant segments drop out exactly.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
open Kpz.Rows Kpz.Experiment
variable {N d n m : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} [NeZero d] {η : Bond d} {h : Two d} {σ : ℝ}

/-- Ordinary complex pairing with an extensive observable. -/
def pairing (A : Obs d 2) (B : ∀ n, Obs d n) (i : ℕ) (P : Segment d) :=
  ntr (P.mat * (padL d 0 P.len i 2 A * B P.len))

/-- Test in the complete marked blocks. -/
def markedPair (η : Bond d) (β : ℝ) (A : Obs d 2) (B : ∀ n, Obs d n) (m : Mark) :=
  ntr (Mark.matrix η β m * (padL d 0 (Mark.width m) (Mark.left m) 2 A * B (Mark.width m)))

/-- The corresponding statistic of an arbitrary list of independent blocks. -/
def onChain (η : Bond d) (β : ℝ) (A : Obs d 2) (B : ∀ n, Obs d n) (i : ℕ) (js : List ℕ) :=
  pairing A B i (chain η β js)

theorem pairing_transport (A : Obs d 2) (B : ∀ n, Obs d n) (i : ℕ) (P : Segment d)
    (h : P.len = n) :
    pairing A B i P = ntr (P.atLength n * (padL d 0 n i 2 A * B n)) := by
  subst n; simp [pairing, Segment.atLength]

theorem markedPair_eq (η : Bond d) (β : ℝ) (A : Obs d 2) (B : ∀ n, Obs d n) (m : Mark) :
    Mark.eval (onChain η β A B) m = markedPair η β A B m := by
  rw [markedPair, Mark.matrix, ← pairing_transport _ _ _ _ (Mark.length η β m)]
  rcases m with ⟨i,j⟩|⟨i,j⟩ <;> simp only [Mark.eval, onChain, chain, Segment.join_empty,
    Mark.segment, Mark.left, Sum.elim_inl, Sum.elim_inr]

variable {A : Obs d 2} {B : ∀ n, Obs d n}

/-- The test ignores any disjoint invariant product factors. -/
structure Trims (V : Rep G (Fin d)) (A : Obs d 2) (B : ∀ n, Obs d n) : Prop where
  dropRight : ∀ {P Q : Segment d} {i}, SpinInvariant V P.mat → SpinInvariant V Q.mat →
    i+2 ≤ P.len → pairing A B i (P.join Q) = pairing A B i P
  dropLeft : ∀ {P Q : Segment d} {i}, SpinInvariant V P.mat → SpinInvariant V Q.mat →
    i+2 ≤ Q.len → pairing A B (P.len+i) (P.join Q) = pairing A B i Q

theorem pairing_head (A : Obs d 2) (B : ∀ n, Obs d n) (P Q : Segment d)
    {i : ℕ} (h : i+2 ≤ P.len) :
    pairing A B i (P.join Q) = ntr (tensor P.mat Q.mat *
      (front P.len Q.len (padL d 0 P.len i 2 A) * B (P.len+Q.len))) := by
  rw [front, pad_nested (by omega) h, zero_add]; rfl

theorem pairing_tail (A : Obs d 2) (B : ∀ n, Obs d n) (P Q : Segment d)
    {i : ℕ} (h : i+2 ≤ Q.len) :
    pairing A B (P.len+i) (P.join Q) = ntr (tensor P.mat Q.mat *
      (back P.len Q.len (padL d 0 Q.len i 2 A) * B (P.len+Q.len))) := by
  rw [back, pad_nested le_rfl h]; rfl

theorem trims_spin (V : Rep G (Fin d)) (A : Obs d 2) (v : Fin N → ℝ) :
    Trims V A (sumSpin (V.act v)) where
  dropRight {P Q i} _ hq h := by
    rw [pairing_head _ _ P Q h, spin_front hq Q.normalized]; rfl
  dropLeft {P Q i} hp _ h := by
    rw [pairing_tail _ _ P Q h, spin_back hp P.normalized]; rfl

theorem trims_ordered (V : Rep G (Fin d)) (q : One d)
    (ha : ∀ (P : Segment d) (i : ℕ), SpinInvariant V P.mat → i+2 ≤ P.len →
      ntr (P.mat * padL d 0 P.len i 2 A) = 0) :
    Trims V A (ordered V q) where
  dropRight {P Q i} hp hq h := by
    rw [pairing_head _ _ P Q h, ordered_front hq Q.normalized _ (ha P i hp h)]; rfl
  dropLeft {P Q i} hp hq h := by
    rw [pairing_tail _ _ P Q h, ordered_back hp P.normalized _ (ha Q i hq h)]; rfl

variable (he : η.h = toCfg h) (hi : Invariant V h)
include he hi

theorem Trims.sees (ht : Trims V A B) (β : ℝ) : SeesBond (onChain η β A B) where
  before l j js hj hlen := by
    have h := ht.dropLeft (interval_invariant he hi β j) (chain_invariant he hi β js)
      (i := l-j-1) (by rw [chain_length]; rw [span] at hlen; omega)
    rw [show (interval η β j).len + (l-j-1) = l by change j+1+(l-j-1) = l; omega] at h
    exact h
  single i j js := by
    simp only [onChain, chain, Segment.join_empty]
    exact ht.dropRight (interval_invariant he hi β _) (chain_invariant he hi β _)
      (by change i+2 ≤ i+j+1+1; omega)
  crossing i j js := by
    simp only [onChain, chain, Segment.join_empty]
    rw [← Segment.join_assoc]
    exact ht.dropRight (P := (interval η β i).join (interval η β j))
      ((interval_invariant he hi β _).tensor (interval_invariant he hi β _))
      (chain_invariant he hi β _) (by change i+2 ≤ i+1+(j+1); omega)

theorem trims_current (v : Fin N → ℝ) (q : One d) :
    Trims V (η.jcur2 (V.act v)) (ordered V q) :=
  trims_ordered V q fun _ _ hp h => hp.current he hi v h

end Kpz.ThermalState.Block
