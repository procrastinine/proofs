import Kpz.ThermalRegister.Entries

/-!
# Splitting the coefficient of a physical matrix unit

The first term acts separately on each register sector. Its trace
adjoint exchanges the site indices and negates the rapidity. The
second term is a single left multiplication, weighted by the
Casimir difference.
-/

noncomputable section

open Matrix Finset
open scoped Kronecker

namespace Kpz.ThermalRegister

open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)


variable (κ c W u : ℝ) (X Y : Matrix α α ℂ) (a b : Fin d)

/-- The sector-preserving polynomial in the mixed Casimir. -/
def preserving (κ c W u : ℝ) (a b : Fin d) (X : Matrix α α ℂ) :=
  ((4*(u^2+W)-κ*c*S.𝔤.Cadj:ℝ):ℂ) • ((1 : Matrix (Fin d) (Fin d) ℂ) a b • X) -
    ((2*κ^2:ℝ):ℂ) • blkM (mix A (mix A (auxHom α _ X))) a b -
    (((κ^2*S.𝔤.Cadj:ℝ):ℂ) + ((4*u*κ:ℝ):ℂ) * Complex.I) • spinEntry A a b X

theorem preserving_sector (Sec : LaxData.Sectors A.T) (i : Fin (Sec.k+1)) :
    Sec.P i (preserving A κ c W u a b X) = preserving A κ c W u a b (Sec.P i X) := by
  simp only [preserving, map_sub, map_smul, blkM_mix, map_sum,
    spinEntry_sector, auxHom_apply, blkM_kron]

theorem pairing_preserving :
    pairing (preserving A κ c W u a b X) Y = pairing X (preserving A κ c W (-u) b a Y) := by
  have h : star ((1 : Matrix (Fin d) (Fin d) ℂ) a b) = (1 : Matrix (Fin d) (Fin d) ℂ) b a := by
    rw [← Matrix.conjTranspose_apply, Matrix.conjTranspose_one]
  have hsub (B C : Matrix α α ℂ) : pairing (B-C) Y = pairing B Y - pairing C Y := by
    rw [pairing, pairing, pairing, conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub]
  have hsub' (B C : Matrix α α ℂ) : pairing X (B-C) = pairing X B - pairing X C := by
    rw [pairing, pairing, pairing, Matrix.mul_sub, Matrix.trace_sub]
  simp only [preserving, hsub, hsub', pairing_smul, pairing_smul', h, pairing_mix₂,
    pairing_spin, star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
    neg_sq, mul_neg, neg_mul, Complex.ofReal_neg]

theorem vertex_formula (hW : 0 < W) (hZ : Zof A κ c * Zof A κ c = (W:ℂ) • 1) :
    let M := auxHom α (Fin d) X
    let Z := Zof A κ c
    let g : ℂ := S.𝔤.Cadj
    ((4*(u^2+W):ℝ):ℂ) • vcj (Rof A κ c W u) X =
      ((4*(u^2+W)-κ*c*S.𝔤.Cadj:ℝ):ℂ) • M -
        ((2*κ^2:ℝ):ℂ) • mix A (mix A M) -
        (((κ^2*S.𝔤.Cadj:ℝ):ℂ) + ((4*u*κ:ℝ):ℂ) * Complex.I) • mix A M +
        (κ:ℂ) • (g • (Z*M) + Z * jointCas A M - jointCas A (Z*M)) := by
  have hne : ((u^2+W:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  intro M Z g
  rw [normalized_sandwich A hW, Complex.ofReal_mul, Complex.ofReal_inv, mul_smul,
    smul_inv_smul₀ hne]
  have he := split_sandwich A hZ X
  dsimp only [M, Z, g] at *
  push_cast
  linear_combination (norm := module) he

theorem entry_formula (hW : 0 < W) (hZ : Zof A κ c * Zof A κ c = (W:ℂ) • 1) :
    let Z := blkM (Zof A κ c) a b
    ((4*(u^2+W):ℝ):ℂ) • blkM (vcj (Rof A κ c W u) X) a b =
      preserving A κ c W u a b X +
      (κ:ℂ) • ((S.𝔤.Cadj:ℂ) • (Z*X) + Z * A.cas X - A.cas (Z*X)) := by
  have he := congrArg (fun B => blkM B a b) (vertex_formula A κ c W u X hW hZ)
  simp only [blkM_smul, blkM_add, blkM_sub, blkM_mix_aux] at he
  simp only [auxHom_apply, jointCas_kron, blkM_jointCas, blkM_mul_kron, blkM_kron] at he
  exact he

theorem pairing_entry (hW : 0 < W) (hZ : Zof A κ c * Zof A κ c = (W:ℂ) • 1)
    {r t : ℝ} (hx : A.cas X = (r:ℂ) • X) (hy : A.cas Y = (t:ℂ) • Y) :
    ((4*(u^2+W):ℝ):ℂ) * pairing X (blkM (vcj (Rof A κ c W u) Y) a b) =
      pairing X (preserving A κ c W u a b Y) +
      ((κ*(S.𝔤.Cadj+t-r):ℝ):ℂ) * pairing X (blkM (Zof A κ c) a b * Y) := by
  rw [← pairing_smul', entry_formula A κ c W u Y a b hW hZ]
  simp only [pairing, hy, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, A.trace_cas_symm,
    hx, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul]
  push_cast
  ring

end Kpz.ThermalRegister
