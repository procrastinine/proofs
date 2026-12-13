module

public import Mbl.TraceBasis.Rounding
public import Mbl.TraceBasis.Matching
public import Mbl.Memory.Plateau

/-!
# Rounding the energy measurement inside physical blocks

Fixing the second coordinate represents a string measurement. We compress
an arbitrary spectral partition to each such block and choose a basis of
the block that predicts its energy label. This keeps degeneracies intact.
-/

@[expose] public section
noncomputable section

namespace Mbl.Measurement

open Matrix Finset Mbl.Memory Mbl.TraceBasis
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {K B I : Type*} [Fintype K] [DecidableEq K] [Fintype B] [DecidableEq B]
    {H V W : Matrix (K × B) (K × B) ℂ}

/-- The projection corresponding to one outcome on the second coordinate. -/
def indicator (K : Type*) [DecidableEq K] (b : B) : Matrix (K × B) (K × B) ℂ :=
  mask Prod.snd b

theorem indicator_projective :
    Projective (indicator K : B → Matrix (K × B) (K × B) ℂ) := by
  have h := partition_projective (U := (1 : Matrix (K × B) (K × B) ℂ))
    (one_mem _) Prod.snd
  rw [show (indicator K : B → Matrix (K × B) (K × B) ℂ) = partition 1 Prod.snd by
    funext b
    simp [partition, indicator]]
  exact h

theorem block_unitary {U : B → Matrix K K ℂ} (h : ∀ b, U b ∈ unitary (Matrix K K ℂ)) :
    blockDiagonal U ∈ unitary (Matrix (K × B) (K × B) ℂ) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, blockDiagonal_conjTranspose,
    ← blockDiagonal_mul, ← blockDiagonal_mul]
  have h₁ : (fun b => (U b)ᴴ * U b) = 1 := funext fun b => (h b).1
  have h₂ : (fun b => U b * (U b)ᴴ) = 1 := funext fun b => (h b).2
  rw [h₁,h₂,blockDiagonal_one]
  exact ⟨rfl,rfl⟩

theorem block_commutes (U : B → Matrix K K ℂ) (b : B) :
    Commute (blockDiagonal U) (indicator K b) := by
  ext ⟨i,a⟩ ⟨j,c⟩
  rw [indicator, mask, Matrix.mul_diagonal, Matrix.diagonal_mul, blockDiagonal_apply]
  by_cases h : a = c
  · subst c
    simp only [ite_true]
    split <;> simp
  · simp [h]

omit [DecidableEq K] in
lemma coords_block (U : B → Matrix K K ℂ) (A : Matrix (K × B) (K × B) ℂ)
    (b : B) (i j : K) :
    coords (blockDiagonal U) A (i,b) (j,b) = coords (U b) (blockDiag A b) i j := by
  simp [coords, Matrix.mul_apply, blockDiagonal_apply, Fintype.sum_prod_type,
    Matrix.star_eq_conjTranspose, blockDiagonal_conjTranspose, ite_mul, mul_ite, Matrix.blockDiag_apply]

variable {P : I → Matrix (K × B) (K × B) ℂ}

/-- The energy outcome need no longer be sharp after compression. -/
def fiber (P : I → Matrix (K × B) (K × B) ℂ) (b : B) (i : I) : Matrix K K ℂ :=
  blockDiag (P i) b

theorem fiber_measurement [Fintype I] (hP : Projective P) (b : B) :
    Mbl.TraceBasis.Measurement (fiber P b) := by
  apply Mbl.TraceBasis.Measurement.of_finite
  · exact fun i => (hP.positive i).submatrix fun j => (j,b)
  · have he : ∑ i, P i = 1 := (hasSum_fintype _).unique hP.total
    have hr := congrArg (blockDiagAddMonoidHom K K B ℂ) he
    rw [map_sum] at hr
    have hs := congrFun hr b
    rw [Finset.sum_apply] at hs
    exact hs.trans (congrFun blockDiag_one b)

theorem block_loss [DecidableEq I] (P : I → Matrix (K × B) (K × B) ℂ)
    {U : B → Matrix K K ℂ} (h : ∀ b, U b ∈ unitary (Matrix K K ℂ)) (l : B → K → I) :
    loss P (partition (blockDiagonal U) (fun i => l i.2 i.1)) =
    (∑ b, loss (fiber P b) (partition (U b) (l b))) / Fintype.card B := by
  rw [loss_partition _ (block_unitary h), Fintype.sum_prod_type_right,
    Fintype.card_prod, Nat.cast_mul]
  simp_rw [coords_block, loss_partition _ (h _), fiber]
  rw [← Finset.sum_div, div_mul_eq_div_div]

end Mbl.Measurement
