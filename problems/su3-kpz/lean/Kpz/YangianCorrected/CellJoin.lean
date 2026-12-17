import Kpz.YangianCorrected.CellWord

/-!
# The exact joins in a partition of a finite row

Once each cell spans a whole step window, splitting at a cell
boundary depends only on the fixed neighbourhood of that boundary.
Consequently choices at the edges can be implemented by inserting
or deleting individual joins, without changing any cell operator.
-/

noncomputable section

namespace Kpz.Yangian.Corrected.CellWord

open Window

variable {A : Type*} [NormedRing A] [StarRing A] {W : Steps A}
variable {d l k : ℕ}

/-- The inverse join, in the order in which the conjugations act. -/
def edge (W : Steps A) (d k : ℕ) := (join W (k-d) k (k+d))⁻¹

def cells (W : Steps A) (d k : ℕ) : List ℕ → List (unitary A × unitary A)
  | [] => []
  | n :: t => (edge W d k,(row W k (k+n))⁻¹) :: cells W d (k+n) t

@[simp] theorem cells_length (W : Steps A) (d k : ℕ) (t : List ℕ) :
    (cells W d k t).length = t.length := by
  induction t generalizing k with
  | nil => rfl
  | cons _ _ ih => simp [cells,ih]

theorem local_step (h : Local W d) (hl : l+d ≤ k) {n : ℕ} (hn : d ≤ n) :
    (row W l (k+n))⁻¹ = (row W l k)⁻¹ * (edge W d k * (row W k (k+n))⁻¹) := by
  have hj := h.join_exact (show l ≤ k-d by omega) (by omega : k-d+d ≤ k)
    (by omega : k+d ≤ k+n)
  rw [edge,← hj,join]
  group

theorem whole (h : Local W d) (hl : l+d ≤ k)
    {t : List ℕ} (ht : ∀ n ∈ t, d ≤ n) :
    (row W l (k+t.sum))⁻¹ = (row W l k)⁻¹ * word (cells W d k t) := by
  induction t generalizing k with
  | nil => simp [word,cells]
  | cons n t ih =>
    rw [List.sum_cons,← add_assoc,ih (by omega : l+d ≤ k+n) (fun j hj => ht _ (by simp [hj])),
      local_step h hl (ht n (by simp)),mul_assoc]
    rfl

theorem split (ρ : unitary A →* AddMonoid.End A) (h : Local W d) (hl : l+d ≤ k)
    {t : List ℕ} (ht : ∀ n ∈ t, d ≤ n) :
    ρ (row W l (k+t.sum))⁻¹ =
      ρ (row W l k)⁻¹ * ∑ b, choose ρ (cells W d k t) b := by
  rw [← expansion,← map_mul,← whole h hl ht]

end Kpz.Yangian.Corrected.CellWord
