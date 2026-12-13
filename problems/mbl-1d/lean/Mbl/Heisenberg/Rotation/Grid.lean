module

public import Mbl.Heisenberg.Interval
public import Mbl.Heisenberg.Locality.Hamiltonian
public import Mbl.Heisenberg.Disorder
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# A fixed grid of cells on the line

A test interval consists of n consecutive cells of B spins each, starting
at site x+1. Cell numbers start at 1. Even when an initial change of basis
depends on the fields, all support estimates can use this fixed grid.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Finset Matrix Mbl.Memory Mbl.Intervals Mbl.Probability.Front
open scoped Matrix.Norms.L2Operator

/-- Parameters of a partition of the interval (x,x+Bn] into equal cells. -/
structure Grid where
  x : ℤ
  B : ℕ
  n : ℕ
  Bpos : 1 ≤ B
  npos : 1 ≤ n

namespace Grid

variable (b : Grid)

def length := b.B * b.n

def right := b.x + b.length

def volume := Finset.Ioc b.x b.right

def cells := Finset.Icc (1 : ℤ) b.n

/-- Number of the cell containing physical site i. -/
def cell (i : ℤ) := (i-b.x-1)/(b.B : ℤ) + 1

/-- Sites in a set of cells, clipped to the volume. -/
def region (s : Finset ℤ) := b.volume.filter fun i => b.cell i ∈ s

/-- Sites in cells i through j. -/
def span (i j : ℤ) := b.region (Finset.Icc i j)

/-- Sites within r cells of cell i. -/
def around (i : ℤ) (r : ℕ) := b.span (i-r) (i+r)

/-- Total up-spin count in this interval. -/
def total : Op b.volume := left b.volume b.right

@[simp] lemma mem_volume {i : ℤ} : i ∈ b.volume ↔ b.x < i ∧ i ≤ b.right := mem_Ioc

@[simp] lemma mem_span {i j z : ℤ} :
    z ∈ b.span i j ↔ z ∈ b.volume ∧ i ≤ b.cell z ∧ b.cell z ≤ j := by
  simp only [span, region, mem_filter, mem_Icc]

@[simp] lemma mem_around {i z : ℤ} {r : ℕ} :
    z ∈ b.around i r ↔ z ∈ b.volume ∧ i-r ≤ b.cell z ∧ b.cell z ≤ i+r := b.mem_span

@[simp] lemma mem_cells {i : ℤ} : i ∈ b.cells ↔ 1 ≤ i ∧ i ≤ b.n := mem_Icc

@[simp] lemma length_volume : b.volume.card = b.length := by
  rw [volume,right,Int.card_Ioc]
  omega

@[simp] lemma count_cells : b.cells.card = b.n := by
  rw [cells,Int.card_Icc]
  omega

theorem cell_le_iff (z k : ℤ) : b.cell z ≤ k ↔ z ≤ b.x + b.B * k := by
  have hp : (0:ℤ) < b.B := by exact_mod_cast b.Bpos
  rw [cell, show ∀ a : ℤ, a+1 ≤ k ↔ a < k from fun a => by omega,
    Int.ediv_lt_iff_lt_mul hp, mul_comm k]
  omega

theorem lt_cell_iff (k z : ℤ) : k < b.cell z ↔ b.x + b.B * k < z :=
  lt_iff_lt_of_le_iff_le (b.cell_le_iff z k)

theorem cell_mem {z : ℤ} (hz : z ∈ b.volume) : b.cell z ∈ b.cells := by
  obtain ⟨hl,hr⟩ := b.mem_volume.mp hz
  rw [mem_cells, show 1 ≤ b.cell z ↔ 0 < b.cell z by omega, b.lt_cell_iff, b.cell_le_iff]
  simp only [right,length,Nat.cast_mul] at hr
  exact ⟨by simpa using hl,hr⟩

theorem span_eq (i j : ℤ) :
    b.span i j = b.volume ∩ Finset.Ioc (b.x+b.B*(i-1)) (b.x+b.B*j) := by
  ext z
  rw [mem_span, mem_inter, mem_Ioc, ← b.cell_le_iff, ← b.lt_cell_iff]
  exact and_congr_right fun _ => by omega

lemma same_cell {i z : ℤ} : b.cell z = i ↔ b.x+b.B*(i-1) < z ∧ z ≤ b.x+b.B*i := by
  rw [← b.cell_le_iff, ← b.lt_cell_iff]
  omega

theorem span_card (i j : ℤ) (h : i ≤ j) :
    (b.span i j).card ≤ b.B * (j-i+1).toNat := by
  rw [b.span_eq]
  refine (Finset.card_le_card inter_subset_right).trans ?_
  rw [Int.card_Ioc]
  rw [show b.x + b.B * j - (b.x + b.B * (i - 1)) = (b.B : ℤ) * (j-i+1) by ring,
    Int.toNat_mul (by omega) (by omega), Int.toNat_natCast]

theorem around_card (i : ℤ) (r : ℕ) : (b.around i r).card ≤ b.B*(2*r+1) := by
  refine (b.span_card (i-r) (i+r) (by omega)).trans ?_
  apply Nat.mul_le_mul_left
  omega

end Grid

end Mbl.Heisenberg.Rotation

