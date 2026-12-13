module

public import Mbl.Heisenberg.Preparation.Core

/-!
# Choosing cuts inside cells

Each cell contains t disjoint candidate strips, with three consecutive
blocks of m spins in each strip and one exterior spin at either end.
One cut is used in each cell except the last. Fixing the spins in its
middle block separates the two neighboring cores.

The left and right choices at a core are independent indices. At the
ends we ignore the index for the missing cut. This lets the geometry be
specified before choosing any of the cuts using the fields.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Finset

structure Windows (b : Grid) where
  m : ℕ
  t : ℕ
  mpos : 1 ≤ m
  tpos : 1 ≤ t
  cell_size : b.B = t*(3*m+2)

namespace Windows

variable {b : Grid} (w : Windows b)

def cut (k : ℤ) (j : Fin w.t) : Cut :=
  ⟨b.x + b.B*(k-1) + 1 + j.val*(3*w.m+2 : ℤ),w.m⟩

def leftEnd (k : ℤ) (i : Fin w.t) : ℤ :=
  if 1 < k then (w.cut (k-1) i).a + 2*w.m else b.x

def rightEnd (k : ℤ) (j : Fin w.t) : ℤ :=
  if k < b.n then (w.cut k j).a + w.m else b.right

def core (k : ℤ) (i j : Fin w.t) :=
  Finset.Ioc (w.leftEnd k i) (w.rightEnd k j)

def controls (k : ℤ) (i j : Fin w.t) :=
  (if 1 < k then (w.cut (k-1) i).mid else ∅) ∪
    (if k < b.n then (w.cut k j).mid else ∅)

def fields (k : ℤ) (i j : Fin w.t) :=
  w.core k i j ∪ (if 1 < k then (w.cut (k-1) i).sites else ∅) ∪
    (if k < b.n then (w.cut k j).sites else ∅)

/-- The exterior sites of a strip are reserved for its boundary bonds.
At a core, the still unrotated bonds join consecutive sites of this interval. -/
def untouched (k : ℤ) (i j : Fin w.t) :=
  Finset.Icc (if 1 < k then (w.cut (k-1) i).a + 3*w.m + 1 else b.x+1)
    (if k < b.n then (w.cut k j).a else b.right)

@[simp] theorem cut_width (k : ℤ) (j : Fin w.t) : (w.cut k j).m = w.m := rfl

lemma size_cast : (b.B : ℤ) = w.t * (3*w.m+2 : ℤ) := by
  exact_mod_cast w.cell_size

theorem size_lower : 3*w.m+2 ≤ b.B :=
  w.cell_size.symm ▸ Nat.le_mul_of_pos_left _ w.tpos

theorem cut_bounds (k : ℤ) (j : Fin w.t) :
    b.x+b.B*(k-1) < (w.cut k j).a ∧ (w.cut k j).a + 3*w.m+1 ≤ b.x+b.B*k := by
  have h₀ : 0 ≤ (j.val : ℤ)*(3*w.m+2 : ℤ) := by positivity
  have h₁ := mul_le_mul_of_nonneg_right
    (show (j.val : ℤ)+1 ≤ w.t by exact_mod_cast j.isLt)
    (show (0:ℤ) ≤ 3*w.m+2 by positivity)
  rw [← w.size_cast] at h₁
  simp only [cut]
  constructor <;> linarith

theorem cut_strip (k : ℤ) (hk : k ∈ b.cells) (j : Fin w.t) :
    (w.cut k j).strip ⊆ b.span k k := by
  intro z hz
  obtain ⟨hl,hr⟩ := w.cut_bounds k j
  simp only [Cut.strip,mem_Icc,cut_width] at hz
  have he := (b.same_cell (z := z) (i := k)).mpr ⟨by omega,by omega⟩
  obtain ⟨hk₁,hk₂⟩ := b.mem_cells.mp hk
  have hv : z ∈ b.volume := by
    have hv₁ := (b.lt_cell_iff 0 z).mp (by omega)
    have hv₂ := (b.cell_le_iff z b.n).mp (by omega)
    simpa [Grid.right,Grid.length,Grid.mem_volume] using And.intro hv₁ hv₂
  exact b.mem_span.mpr ⟨hv,he.ge,he.le⟩

lemma cut_strips_order (k : ℤ) {i j : Fin w.t} (h : i < j) :
    (w.cut k i).a + 3*w.m+1 < (w.cut k j).a := by
  have hm := mul_le_mul_of_nonneg_right
    (show (i.val : ℤ)+1 ≤ j.val by exact_mod_cast h)
    (show (0:ℤ) ≤ 3*w.m+2 by positivity)
  simp only [cut]
  linarith

lemma cut_strips_disjoint (k : ℤ) {i j : Fin w.t} (h : i ≠ j) :
    Disjoint (w.cut k i).strip (w.cut k j).strip := by
  apply disjoint_left.mpr
  intro z hi hj
  simp only [Cut.strip,mem_Icc,cut_width] at hi hj
  rcases lt_or_gt_of_ne h with h | h <;> have := w.cut_strips_order k h <;> omega

end Windows
end Mbl.Heisenberg.Rotation
