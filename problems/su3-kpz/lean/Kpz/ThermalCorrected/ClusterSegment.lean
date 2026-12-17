import Kpz.ThermalCorrected.ClusterMoment
import Kpz.ThermalCorrected.CellVariance
import Kpz.ThermalCorrected.SpinWindow

/-!
# The spin state of a connected collection

The physical state is the tensor product over the original renewal
blocks. Joining cells commutes with this construction. Its density
is invariant under the total spin of the selected interval even for
a reducible site.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

open Kpz.ThermalState.Block Kpz.Experiment Kpz.Yangian.Corrected
open scoped MatrixOrder ComplexOrder
variable {q : One d} {S : Cartesian (One d)}


variable {m : ℕ}

lemma segment_symmetry (η : Bond d) (β : ℝ) (hc : η.Conserves q) (js : List ℕ) :
    Commute (chain η β js).mat (sumSpin q (chain η β js).len) := by
  induction js with
  | nil => exact Commute.one_left _
  | cons j js ih =>
    let P : Obs d (j+1) := (interval η β j).mat
    let Q := (chain η β js).mat
    let k := (chain η β js).len
    have hh : Commute P (sumSpin q (j+1)) := state_invariant η β hc j
    have hl : Commute (front (j+1) k P) (front (j+1) k (sumSpin q (j+1))) := by
      rw [commute_iff_eq,← front_mul,← front_mul,hh.eq]
    have hr : Commute (back (j+1) k Q) (back (j+1) k (sumSpin q k)) := by
      rw [commute_iff_eq,← back_mul,← back_mul,ih.eq]
    change Commute (tensor P Q) (sumSpin q (j+1+k))
    rw [tensor_eq,split_spin]
    exact (hl.mul_left (commute_parts _ _).symm).add_right ((commute_parts _ _).mul_left hr)

lemma segment_data (P : Segment d) (h : P.len = n) :
    0 ≤ P.atLength n ∧ ntr (P.atLength n) = 1 ∧
    (∀ q : One d, Commute P.mat (sumSpin q P.len) → Commute (P.atLength n) (sumSpin q n)) ∧
    (∀ q : One d, qᴴ = q → (segmentVariance q P:ℂ) =
      ntr (P.atLength n * (sumSpin q n * sumSpin q n))) := by
  subst n
  rw [Segment.atLength,dite_eq_left rfl]
  exact ⟨P.nonneg,P.normalized,fun _ h => h,fun _ h => segmentVariance_real h _⟩

namespace Renewal.Cluster

def blocks (w : Cluster m) := (chain w).flatMap Cell.blocks

def segment (η : Bond d) (β : ℝ) (w : Cluster m) :=
  Kpz.ThermalState.Block.chain η β (blocks w)

theorem segment_size (η : Bond d) (β : ℝ) (w : Cluster m) :
    (segment η β w).len = size w := by
  rw [segment,blocks,chain_length,size]
  generalize chain w = js
  induction js with
  | nil => rfl
  | cons i js ih =>
    rw [List.flatMap_cons,span_append,span_eq,ih]
    simp [duration,Cell.size]

theorem segment_single {w : Cluster m} (hl : links w = 0) :
    segment η β w = Cell.segment η β w.1 := by
  obtain ⟨i,l⟩ := w
  have he : l = [] := List.length_eq_zero_iff.mp hl
  simp [he,segment,Cell.segment,blocks,chain]

lemma width (w : Cluster m) : size w = Cell.size w.1 + (w.2.map Cell.size).sum := rfl

def density (η : Bond d) (β : ℝ) (w : Cluster m) (n : ℕ) :=
  (segment η β w).atLength n

lemma density_valid {w : Cluster m} (hn : size w = n) (η : Bond d) (β : ℝ) :
    0 ≤ density η β w n ∧ ntr (density η β w n) = 1 :=
  ⟨(segment_data _ ((segment_size η β w).trans hn)).1,
    (segment_data _ ((segment_size η β w).trans hn)).2.1⟩

lemma density_symmetry {w : Cluster m} (hn : size w = n) (hc : η.Conserves q) (β : ℝ) :
    Commute (density η β w n) (sumSpin q n) :=
  (segment_data _ ((segment_size η β w).trans hn)).2.2.1 q (segment_symmetry η β hc _)

lemma density_variance {w : Cluster m} (hn : size w = n) (hq : qᴴ = q) (hl : links w = 0) :
    (Cell.spread η β q w.1:ℂ) = 4 * ntr (density η β w n * (sumSpin q n * sumSpin q n)) := by
  have he := (segment_data _ ((segment_size η β w).trans hn)).2.2.2 q hq
  rw [Cell.spread,← segment_single hl,Complex.ofReal_mul,Complex.ofReal_ofNat,he]
  rfl

end Renewal.Cluster

end Kpz.ThermalTransport.FiniteRow
