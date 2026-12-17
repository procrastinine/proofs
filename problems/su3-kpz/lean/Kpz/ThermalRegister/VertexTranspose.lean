import Kpz.ThermalRegister.EntryFormula

/-!
# The transpose test for a two-eigenvalue family

For a single site, a symmetrizing weight is determined by an edge ratio.
The graph used here only tests multiplication by the spin generators.
In particular the argument does not require a fused realization of the
physical representation.
-/

noncomputable section

open Matrix Finset
open scoped Kronecker

namespace Kpz.ThermalRegister

open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)


omit [DecidableEq α] in
theorem pairing_swap (X Y : Matrix α α ℂ) : star (pairing X Y) = pairing Y X := by
  rw [pairing, pairing, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]

variable (Sec : LaxData.Sectors A.T)

def separated (i j : Fin (Sec.k+1)) : Prop :=
  ∀ b X, Sec.P j (A.T b * Sec.P i X) = 0

/-- A weight for which the only allowed generator edges have matching
Casimir ratios. The weight on the scalar sector may be zero. -/
structure Ratios where
  eigen : Fin (Sec.k+1) → ℝ
  D : Fin (Sec.k+1) → ℝ
  cas : ∀ i X, A.cas (Sec.P i X) = (eigen i:ℂ) • Sec.P i X
  edge : ∀ i j,
    D j * (S.𝔤.Cadj + eigen i - eigen j) = D i * (S.𝔤.Cadj + eigen j - eigen i) ∨
    separated A Sec i j ∨ separated A Sec j i

variable {A Sec}
variable (B : Ratios A Sec)
variable (κ c W u : ℝ) (X Y : Matrix α α ℂ) (a b : Fin d)

theorem separated.no_pair {i j : Fin (Sec.k+1)} (hij : i ≠ j)
    (h : separated A Sec i j) :
    pairing (Sec.P j Y) (blkM (Zof A κ c) a b * Sec.P i X) = 0 := by
  have h1 : blkM (1 : Cell α d) a b = (1 : Matrix (Fin d) (Fin d) ℂ) a b •
      (1 : Matrix α α ℂ) := by
    rw [← blkM_kron, Matrix.one_kronecker_one]
  rw [pairing_proj A]
  unfold separated at h
  simp only [Zof_eq, Xof, blkM_add, blkM_smul, blkM_sum, blkM_kron, h1, Matrix.add_mul,
    Matrix.smul_mul, Matrix.one_mul, sum_mul, map_add, map_smul, map_sum, h, smul_zero,
    sum_const_zero, Sec.P_orth hij.symm, add_zero, pairing, Matrix.mul_zero, trace_zero]

theorem Ratios.paired {i j : Fin (Sec.k+1)} (B : Ratios A Sec) :
    (B.D j:ℂ) * (((κ*(S.𝔤.Cadj+B.eigen i-B.eigen j):ℝ):ℂ) *
      pairing (Sec.P i X) (blkM (Zof A κ c) b a * Sec.P j Y)) =
    (B.D i:ℂ) * (((κ*(S.𝔤.Cadj+B.eigen j-B.eigen i):ℝ):ℂ) *
      pairing (Sec.P i X) (blkM (Zof A κ c) b a * Sec.P j Y)) := by
  rcases B.edge i j with h | h | h
  · have hc := congrArg (fun r : ℝ => (r:ℂ)) h
    push_cast at hc ⊢
    linear_combination (κ:ℂ) * pairing (Sec.P i X) (blkM (Zof A κ c) b a * Sec.P j Y) * hc
  · by_cases hij : i = j
    · subst j; rfl
    have he := congrArg star (separated.no_pair κ c X Y a b hij h)
    rw [pairing_swap, pairing_left _ _ _ (Zof_herm A κ c), star_zero] at he
    simp only [he, mul_zero]
  · by_cases hij : i = j
    · subst j; rfl
    simp only [separated.no_pair κ c Y X b a (Ne.symm hij) h, mul_zero]

theorem preserving_paired (D : Fin (Sec.k+1) → ℝ) (i j : Fin (Sec.k+1)) :
    (D j:ℂ) * pairing (Sec.P i X) (preserving A κ c W u a b (Sec.P j Y)) =
    (D i:ℂ) * pairing (Sec.P i X) (preserving A κ c W u a b (Sec.P j Y)) := by
  by_cases hij : i = j
  · subst j; rfl
  rw [pairing_proj A, preserving_sector, Sec.P_orth hij]
  simp [preserving, pairing, blkM_zero]

/-- The entrywise transpose relation, including the degenerate scalar
weight. It is valid at every real rapidity. -/
theorem Ratios.vertex (B : Ratios A Sec) (hW : 0 < W)
    (hZ : Zof A κ c * Zof A κ c = (W:ℂ) • 1) (i j : Fin (Sec.k+1)) :
    (B.D j:ℂ) * pairing (blkM (vcj (Rof A κ c W u) (Sec.P i X)) a b) (Sec.P j Y) =
    (B.D i:ℂ) * pairing (Sec.P i X) (blkM (vcj (Rof A κ c W (-u)) (Sec.P j Y)) b a) := by
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (show (4*(u^2+W):ℝ) ≠ 0 by positivity))
  have hl := congrArg star (pairing_entry A κ c W u (Sec.P j Y) (Sec.P i X) a b hW hZ
    (B.cas j Y) (B.cas i X))
  simp only [star_add, star_mul', pairing_swap] at hl
  rw [Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal, pairing_preserving,
    pairing_left _ _ _ (Zof_herm A κ c)] at hl
  have hr := pairing_entry A κ c W (-u) (Sec.P i X) (Sec.P j Y) b a hW hZ
    (B.cas i X) (B.cas j Y)
  rw [neg_sq] at hr
  rw [mul_left_comm, hl, mul_left_comm _ (B.D i:ℂ), hr, mul_add, mul_add,
    preserving_paired κ c W (-u) X Y b a B.D i j, Ratios.paired κ c X Y a b B]

end Kpz.ThermalRegister
