import Kpz.Profile.ScatterFlatten
import Kpz.Profile.CoherentSymmetric

/-!
# The height-one rectangle is the symmetric-power Lax operator

The auxiliary generator is exactly the one in the finite-row model,
divided by the macroscopic scale. The quadratic relation follows by
reading its two-point spectrum in blocks. Its first moment is computed
in the Haar frame, including the finite shift by half a unit.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable (d s : ℕ) (N : ℝ)

def symmetricSpin : Matrix (Fin d) (Fin d) (Matrix (SymIdx d s) (SymIdx d s) ℂ) :=
  (N : ℂ)⁻¹ • (Matrix.of (fun x y => symG y x) - (((s : ℂ) - 1) / 2) • 1)

lemma flatten_symmetricSpin :
    flatten (symmetricSpin d s N) = (N : ℂ)⁻¹ • Zop (symL d s) (symU d s) := by
  rw [symmetricSpin, Zop, map_smul, map_sub, map_smul, map_one]
  congr 2
  ext ⟨a, x⟩ ⟨b, y⟩
  rw [flatten_apply, of_apply, Xop_apply, symRep_g]

lemma symmetricSpin_herm (x y : Fin d) :
    (symmetricSpin d s N x y)ᴴ = symmetricSpin d s N y x := by
  have hs : (symG (s := s) y x)ᴴ = symG x y := symRep_star _ _
  by_cases h : x = y
  · subst y
    simp [symmetricSpin, hs]
  simp [symmetricSpin, hs, h, Ne.symm h]

lemma symmetricSpin_square :
    symmetricSpin d s N * symmetricSpin d s N =
      (((((s : ℝ) / N + 1 / N) / 2 : ℝ) : ℂ) ^ 2) •
        (1 : Matrix (Fin d) (Fin d) (Matrix (SymIdx d s) (SymIdx d s) ℂ)) := by
  apply flatten.injective
  rw [map_mul, map_smul, map_one, flatten_symmetricSpin, smul_mul_smul_comm,
    Z_mul_Z (symCommU d s), smul_smul]
  congr 1
  unfold W0
  push_cast
  ring

def width (N : ℝ) (a : RowLabel) : ℕ := ⌊N * a.r⌋₊

abbrev SymBasis (d : ℕ) (N : ℝ) (a : RowLabel) := SymIdx d (width N a)

variable [NeZero d] (a : RowLabel)

def symmetricRow : Rectangle (SymBasis d N a) (Fin d) N a where
  height := 1
  height_le := by simpa using (NeZero.one_le : 1 ≤ d)
  Z := symmetricSpin d (width N a) N
  quadratic := by
    constructor
    · exact symmetricSpin_herm _ _ _
    · rw [Nat.cast_one]
      exact symmetricSpin_square d (width N a) N

variable {d N a}

lemma symmetricRow_moment (hd : 2 ≤ d) {P : Plane (Fin d)} (hP : P ∈ orbit (firstLine d)) :
    (symmetricRow d N a).moment (symmetricFrame (width N a) hd) P P := by
  unfold Rectangle.moment
  ext i j
  simp only [Coherent.expectation, of_apply, symmetricFrame_proj _ hd hP, symmetricRow,
    symmetricSpin, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_smul, Matrix.mul_sub,
    trace_smul, trace_sub, smul_eq_mul, symmetric_symbol _ _ hP, spinMean, spin, Matrix.add_apply]
  by_cases h : i = j
  · subst j
    simp only [Matrix.one_apply_eq]
    rw [Matrix.mul_one, symmetric_trace _ _ hP, rounded, width]
    push_cast
    ring
  simp only [Matrix.one_apply_ne h]
  rw [Matrix.mul_zero, trace_zero, rounded, width]
  push_cast
  ring

lemma symmetricRow_moment_ae (hd : 2 ≤ d) (N : ℝ) (a : RowLabel) :
    ∀ᵐ P ∂orbitLaw (firstLine d),
      (symmetricRow d N a).moment (symmetricFrame (width N a) hd) P P :=
  (orbitLaw_supported _).mono fun _ h => symmetricRow_moment hd h

end Kpz.Profile.Scatter
