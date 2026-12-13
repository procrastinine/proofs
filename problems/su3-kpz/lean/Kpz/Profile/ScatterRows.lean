import Kpz.Profile.ScatterAllHeights
import Kpz.Profile.LimitEmbedding
import Kpz.Profile.WaveRectangleRows

/-!
# Physical rows on the independent rectangular registers

The matrix of a finite row acts on its own register and the physical
interval. Extending that matrix by identities on every other register
lets us compose any ordered list on a common Hilbert space. The same
extension applied to each physical gate gives exactly this row matrix.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows

namespace Kpz.Profile.Scatter

variable {α : Type} [Fintype α] [DecidableEq α] {n d : ℕ} [NeZero d]
  (S : Kpz.LaxFamily.Setting n d) (hS : IsDefiningSU S)
  {a : α → ℕ} (ha : ∀ i, a i ≤ d) (ha₁ : ∀ i, 1 ≤ a i)
  (s : α → RowLabel) (N : ℝ)

def localGate (i : α) : Gate (ExteriorSite ha s N i) d :=
  (exteriorRectangle (ha i) (width N (s i))).realGate S hS (ha i) (ha₁ i) (N * (s i).v)

abbrev IntervalMatrix (r : ℕ) :=
  Matrix (ExteriorRegister ha s N × Cfg d r) (ExteriorRegister ha s N × Cfg d r) ℂ

def physicalGate (i : α) :
    Matrix (ExteriorRegister ha s N × Fin d) (ExteriorRegister ha s N × Fin d) ℂ :=
  Cut.extend (Fin d) (localFactor (ExteriorSite ha s N) i) (localGate S hS ha ha₁ s N i).R

def rowUnitary (r : ℕ) (i : α) : IntervalMatrix ha s N r :=
  Cut.extend (Cfg d r) (localFactor (ExteriorSite ha s N) i)
    ((localGate S hS ha ha₁ s N i).Ug (r := r))

def listUnitary (r : ℕ) (L : List α) : IntervalMatrix ha s N r :=
  (L.map (rowUnitary S hS ha ha₁ s N r)).prod

lemma rowUnitary_product (r : ℕ) (i : α) :
    rowUnitary S hS ha ha₁ s N r i =
      ((lI r).map fun j => thA j (physicalGate S hS ha ha₁ s N i)).prod := by
  simp only [rowUnitary, Gate.Ug, Gate.Rg, map_list_prod, List.map_map, Function.comp_def,
    Cut.extend_thA, physicalGate]

lemma rowUnitary_star (r : ℕ) (i : α) :
    (rowUnitary S hS ha ha₁ s N r i)ᴴ * rowUnitary S hS ha ha₁ s N r i = 1 := by
  rw [rowUnitary, Cut.extend_adj _ (localFactor_adjoint _ _), ← map_mul,
    (Gate.Ug_unitary _).1, map_one]

lemma listUnitary_star (r : ℕ) (L : List α) :
    (listUnitary S hS ha ha₁ s N r L)ᴴ * listUnitary S hS ha ha₁ s N r L = 1 := by
  induction L with
  | nil => simp [listUnitary]
  | cons i L ih =>
    have h : listUnitary S hS ha ha₁ s N r (i :: L) = rowUnitary S hS ha ha₁ s N r i *
        listUnitary S hS ha ha₁ s N r L := rfl
    rw [h, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (rowUnitary S hS ha ha₁ s N r i)ᴴ, rowUnitary_star, Matrix.one_mul, ih]

end Kpz.Profile.Scatter
