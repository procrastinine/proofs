import Kpz.ThermalRegister.TwoEigen

/-!
# Unfolding a single scattering matrix

A quadratic minimal polynomial lets us express the single-vertex
scattering operator as a polynomial in `mix` plus a single term
depending on the Casimir difference. This formula works for any
physical representation in a two-eigenvalue family.
-/

noncomputable section

open Matrix Finset
open scoped Kronecker

namespace Kpz.ThermalRegister

open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)


private theorem split_identity {E : Type} [AddCommGroup E] [Module ℂ E]
    {X Y Z XZ M L R U U₂ CZ ZC MZ : E} {k c w g : ℂ}
    (h₁ : CZ + (2:ℂ) • U = ZC + (2:ℂ) • L)
    (h₂ : U - (R + MZ) = k • U₂)
    (h₃ : (2:ℂ) • MZ = -(g • (XZ - c • X)))
    (h₄ : k • L = w • X - Y) (h₅ : k • R = Y - w • X)
    (h₆ : Z - XZ = k • M) :
    (4:ℂ) • Y = (4*w-k*c*g) • X - (2*k^2) • U₂ - (k^2*g) • M +
      k • (g • Z + ZC - CZ) := by
  linear_combination (norm := module) k • h₁ - (2*k) • h₂ - k • h₃ + (2:ℂ) • h₄ -
    (2:ℂ) • h₅ - (k*g) • h₆

/-- The only term that can change sectors is a multiple of left
multiplication by the Lax operator, corrected by the difference of
the two Casimirs. -/
theorem split_sandwich {κ c W : ℝ} (hZ : Zof A κ c * Zof A κ c = (W:ℂ) • 1)
    (X : Matrix α α ℂ) :
    let Z := Zof A κ c
    let M := auxHom α (Fin d) X
    let g : ℂ := S.𝔤.Cadj
    (4:ℂ) • (Z * M * Z) =
      (4*(W:ℂ) - (κ:ℂ)*c*g) • M - (2*(κ:ℂ)^2) • mix A (mix A M) -
        ((κ:ℂ)^2*g) • mix A M +
      (κ:ℂ) • (g • (Z*M) + Z * jointCas A M - jointCas A (Z*M)) := by
  intro Z M g
  refine split_identity (L := Z * mix A M) (R := mix A M * Z)
    (U := mix A (Z*M)) (MZ := M * mix A Z) (XZ := M * Z) ?_ ?_ ?_ ?_ ?_
    (mix_comm A κ c X)
  · have h := casimir_Zof A κ c M
    rw [Matrix.mul_add, Matrix.mul_smul] at h
    exact h
  · have h := congrArg (mix A) (mix_comm A κ c X)
    rw [map_sub, map_smul, mix_right] at h
    exact h
  · rw [← Matrix.mul_smul, twice_mix_Zof, jointCas_Zof, Matrix.mul_neg, Matrix.mul_smul,
      Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
  · rw [← Matrix.mul_smul, ← mix_comm, Matrix.mul_sub, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hZ, Matrix.smul_mul, Matrix.one_mul]
  · rw [← Matrix.smul_mul, ← mix_comm, Matrix.sub_mul, Matrix.mul_assoc M Z Z, hZ,
      Matrix.mul_smul, Matrix.mul_one]

theorem normalized_sandwich {κ c W : ℝ} (hW : 0 < W) (u : ℝ) (X : Matrix α α ℂ) :
    let Z := Zof A κ c
    let M := auxHom α (Fin d) X
    vcj (Rof A κ c W u) X =
      (((u^2+W)⁻¹:ℝ):ℂ) •
        ((u:ℂ)^2 • M - ((u:ℂ)*Complex.I*κ) • mix A M + Z * M * Z) := by
  intro Z M
  rw [vcj_apply, conj_Rof A _ _ _ _ (by positivity)]
  change _ • (_ * M * _) = _
  congr 1
  rw [mul_smul, ← mix_comm]
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.one_mul, smul_sub, smul_smul, Complex.I_mul_I]
  module

end Kpz.ThermalRegister
