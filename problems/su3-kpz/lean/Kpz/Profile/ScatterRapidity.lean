import Kpz.Profile.ScatterSymmetric
import Kpz.Profile.ScatterPieri

/-!
# Scaling the symmetric interchange

The two symmetric-power generators are embedded in distinct auxiliary
registers. Their real rapidity difference in the Pieri interchange
is half the scaled difference of the macroscopic rapidities.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily Kpz.Inputs Kpz.Rows.Finite

namespace Kpz.Profile.Scatter

variable (d : ℕ) [NeZero d] {N : ℝ} (a b : RowLabel)

def symFirst (N : ℝ) : Rectangle (SymBasis d N a × SymBasis d N b) (Fin d) N a :=
  (symmetricRow d N a).extend (auxHom _ _) conjTranspose_auxHom

def symSecond (N : ℝ) : Rectangle (SymBasis d N a × SymBasis d N b) (Fin d) N b :=
  (symmetricRow d N b).extend (siteHom _ _) conjTranspose_siteHom

def symInterchange (N : ℝ) : unitaryGroup (SymBasis d N a × SymBasis d N b) ℂ :=
  pieriUnitary d (width N a) (width N b) (N * (a.v - b.v) / 2)

lemma flatten_symFirst :
    rA (flatten (symFirst d a b N).Z) =
      (N : ℂ)⁻¹ • Zop (LAt d (width N a) (width N b)) (Ut d (width N a) (width N b)) := by
  change rA (flatten ((auxHom (SymBasis d N a) (SymBasis d N b)).mapMatrix
    (symmetricSpin d (width N a) N))) = _
  rw [flatten_cross, flatten_symmetricSpin, pieri_ZA, ← emb13Hom_apply, map_smul]
  rfl

lemma flatten_symSecond :
    rA (flatten (symSecond d a b N).Z) =
      (N : ℂ)⁻¹ • Zop (LBt d (width N a) (width N b)) (Ut d (width N a) (width N b)) := by
  change rA (flatten ((siteHom (SymBasis d N a) (SymBasis d N b)).mapMatrix
    (symmetricSpin d (width N b) N))) = _
  rw [flatten_last, flatten_symmetricSpin, pieri_ZB, ← emb23Hom_apply, map_smul]
  rfl

private lemma flatten_scaled {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {d : ℕ} {a : RowLabel}
    (hN : 0 < N) (R : Rectangle (ι × κ) (Fin d) N a)
    {Z : Matrix (ι × κ × Fin d) (ι × κ × Fin d) ℂ}
    (hz : rA (flatten R.Z) = (N : ℂ)⁻¹ • Z) (z : ℝ) :
    rA (flatten (R.factor z)) =
      (N : ℂ)⁻¹ • (((N * (z + a.v) : ℝ) : ℂ) • 1 + Complex.I • Z) := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [Rectangle.factor, map_add, map_smul, map_one, hz, Complex.ofReal_mul,
    Complex.ofReal_add, smul_add, smul_smul, inv_mul_cancel_left₀ hn,
    mul_comm Complex.I (N : ℂ)⁻¹]

theorem symmetric_intertwines (hN : 0 < N) (z : ℝ) :
    Intertwines (symInterchange d a b N).val
      ((symFirst d a b N).factor z * (symSecond d a b N).factor z)
      ((symSecond d a b N).factor z * (symFirst d a b N).factor z) := by
  apply flatten_intertwines_pair
  have he := (pieriPairT d (width N a) (width N b)).rll
    (N * (z + a.v)) (N * (z + b.v)) (N * (a.v - b.v) / 2) (by ring)
  rw [← pieriMatrix_emb] at he
  rw [map_mul, map_mul, map_mul, map_mul,
    flatten_scaled hN _ (flatten_symFirst d a b),
    flatten_scaled hN _ (flatten_symSecond d a b),
    smul_mul_smul_comm, smul_mul_smul_comm, Matrix.mul_smul, Matrix.smul_mul]
  exact congrArg (_ • ·) he

theorem symmetric_RLL (hN : 0 < N) :
    RLL (symInterchange d a b N).val (symFirst d a b N) (symSecond d a b N) where
  zero := by simpa only [Complex.ofReal_zero] using symmetric_intertwines d a b hN 0
  one := by simpa only [Complex.ofReal_one] using symmetric_intertwines d a b hN 1

end Kpz.Profile.Scatter
