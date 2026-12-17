import Kpz.ThermalState.Decay

/-!
# Finite-range interactions on an inhomogeneous open interval

Each term is assigned to the last site of its supporting interval.
No symmetry, commutation, or relation between the interactions on
different intervals is required.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.Setting Kpz.CurrentBound
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalState

variable {d n w : ℕ} {K : ℝ}

/-- Bounded interactions with at most w consecutive sites per term. -/
structure FiniteRange (A : Fin n → Obs d n) (w : ℕ) (K : ℝ) : Prop where
  positive : 1 ≤ w
  nonneg : 0 ≤ K
  herm : ∀ i, (A i)ᴴ = A i
  norm : ∀ i, ‖A i‖ ≤ K
  before : ∀ i, Before (i.val+1) (A i)
  after : ∀ i, After (i.val+1-w) (A i)

namespace FiniteRange

variable {A B : Fin n → Obs d n} (h : FiniteRange A w K)
include h

theorem widen {w' : ℕ} {K' : ℝ} (hw : w ≤ w') (hk : K ≤ K') :
    FiniteRange A w' K' :=
  ⟨h.positive.trans hw, h.nonneg.trans hk, h.herm, fun i => (h.norm i).trans hk,
    h.before,fun i => (h.after i).weaken (by omega)⟩

theorem add {J : ℝ} (hb : FiniteRange B w J) :
    FiniteRange (A+B) w (K+J) where
  positive := h.positive
  nonneg := add_nonneg h.nonneg hb.nonneg
  herm i := by rw [Pi.add_apply,conjTranspose_add,h.herm,hb.herm]
  norm i := norm_add_le_of_le (h.norm _) (hb.norm _)
  before i := (h.before i).add (hb.before i)
  after i := (h.after i).add (hb.after i)

theorem scale (s : ℝ) : FiniteRange (s • A) w (|s| * K) where
  positive := h.positive
  nonneg := mul_nonneg (abs_nonneg _) h.nonneg
  herm i := by rw [Pi.smul_apply,conjTranspose_smul,star_trivial,h.herm]
  norm i := by
    rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h.norm _) (abs_nonneg _)
  before i := (h.before i).real _
  after i := (h.after i).real _

theorem total_herm : (∑ i, A i)ᴴ = ∑ i, A i := by
  rw [conjTranspose_sum]
  exact sum_congr rfl fun i _ => h.herm i

theorem bound (s : Finset (Fin n)) : ‖∑ i ∈ s, A i‖ ≤ (s.card:ℝ) * K := by
  simpa using norm_sum_le_of_le s (fun i _ => h.norm i)

theorem separated [NeZero d] {i j : Fin n} (hi : i.val + w ≤ j.val) :
    Commute (A i) (A j) :=
  commute_separate (h.before i) ((h.after j).weaken (by omega))

def retain (A : Fin n → Obs d n) (P : Fin n → Prop) [DecidablePred P] (i : Fin n) :=
  if P i then A i else 0

theorem restrict (P : Fin n → Prop) [DecidablePred P] :
    FiniteRange (retain A P) w K where
  positive := h.positive
  nonneg := h.nonneg
  herm i := by unfold retain; split; exact h.herm _; simp
  norm i := by unfold retain; split; exact h.norm _; rw [norm_zero]; exact h.nonneg
  before i := by unfold retain; split; exact h.before _; exact Avoid.zero
  after i := by unfold retain; split; exact h.after _; exact Avoid.zero

def tail (w : ℕ) (A : Fin n → Obs d n) (k : ℕ) :=
  retain A (fun i => k ≤ i.val+1-w)

def head (w : ℕ) (A : Fin n → Obs d n) (k p : ℕ) :=
  retain (tail w A k) (fun i => i.val < p)

def gap (w : ℕ) (A : Fin n → Obs d n) (k p : ℕ) :=
  retain (tail w A k) (fun i => i.val < p ∨ p ≤ i.val+1-w)

omit h in
lemma tail_zero (w : ℕ) (A : Fin n → Obs d n) : tail w A 0 = A := by
  funext i
  simp [tail, retain]

theorem tail_range (k : ℕ) : FiniteRange (tail w A k) w K := h.restrict _

theorem head_range (k p : ℕ) : FiniteRange (head w A k p) w K := (h.tail_range k).restrict _

theorem gap_range (k p : ℕ) : FiniteRange (gap w A k p) w K := (h.tail_range k).restrict _

theorem tail_after (p : ℕ) : After p (∑ i, tail w A p i) := by
  refine Avoid.sum _ _ fun i _ => ?_
  unfold tail retain
  split
  · exact (h.after i).weaken ‹_›
  · exact Avoid.zero

theorem head_before (k p : ℕ) : Before p (∑ i, head w A k p i) := by
  refine Avoid.sum _ _ fun i _ => ?_
  unfold head retain
  split
  · exact ((h.tail_range k).before i).weaken ‹_›
  · exact Avoid.zero

theorem gap_eq {k p : ℕ} (hk : k ≤ p) :
    gap w A k p = head w A k p + tail w A p := by
  have hw := h.positive
  funext i
  simp only [Pi.add_apply,gap,head,tail,retain]
  split_ifs <;> first | omega | simp

end FiniteRange
end Kpz.ThermalState
