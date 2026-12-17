import Kpz.Yangian.PolynomialGate
import Kpz.ThermalCurrent.Contraction

/-!
# The unitary gate of a tensor product graph

Multiplication by i gives a skew-adjoint gate at zero rapidity.
The parity on that slice follows from the edge rule alone.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker

namespace Kpz.ThermalRegister

variable {N : ℕ} {G : LieAlg N}
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (A : Rep G α) (B : Rep G β)

open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.Setting Kpz.ThermalCurrent

variable {A B} [Nonempty α] {d : ℕ} {V : Rep G (Fin d)}
  {J : Type} [Fintype J] {P : PairSpectrum A V J} {root : J} {z : ℝ → J → ℂ}

def spectralGate (h : P.Labels root z) (u : ℝ) : Gate α d where
  R := Complex.I • P.op (z u)
  unit_left := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, (h.unitary u).1, smul_smul,
      Complex.star_def, Complex.conj_I,neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  unit_right := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, (h.unitary u).2, smul_smul,
      Complex.star_def, Complex.conj_I,mul_neg, Complex.I_mul_I, neg_neg, one_smul]

variable (h : P.Labels root z)

theorem spectral_intertwines (u : ℝ) : GateAt A V u (spectralGate h u).R := by
  constructor
  · intro a
    exact ((h.gate u).total a).smul_left Complex.I
  intro a
  rw [spectralGate]
  dsimp only
  rw [Matrix.smul_mul, Matrix.mul_smul, (h.gate u).intertwine]

theorem spectral_rotates (u : ℝ) : Rotates (spectralGate h u) A V :=
  (spectral_intertwines h u).total

include h in
theorem spectral_neg (u : ℝ) : P.op (z (-u)) = (P.op (z u))ᴴ := by
  have hp (x : ℝ) : phase x (-u) = star (phase x u) := by
    have h₁ : star (phase x u) = phase (-x) u := by
      simp [phase, sub_eq_add_neg, neg_div,neg_mul]
    rw [h₁, phase, phase, Complex.ofReal_neg, Complex.ofReal_neg,
      show -(u:ℂ) + Complex.I/2*x = -((u:ℂ)+Complex.I/2*(-x)) by ring,
      show -(u:ℂ) - Complex.I/2*x = -((u:ℂ)-Complex.I/2*(-x)) by ring,neg_div_neg_eq]
  rw [P.op_star]
  apply congrArg P.op
  funext j
  apply along_graph (p:=fun i => z (-u) i = star (z u i)) P.preconnected (root:=root) _ _ j
  · rw [h.root_value,h.root_value,star_one]
  intro l k e hk
  rw [h.step e,h.step e u,star_mul',hk,hp]

theorem spectral_skew (u : ℝ) : (spectralGate h u).Rᴴ = -(spectralGate h (-u)).R := by
  simp only [spectralGate,conjTranspose_smul,Complex.star_def,Complex.conj_I,
    neg_smul,spectral_neg h]

theorem spectral_skew_zero : (spectralGate h 0).Rᴴ = -(spectralGate h 0).R := by
  simpa only [neg_zero] using spectral_skew h 0

variable (g : J → ℕ) (h₀ : g root = 0)
  (hg : ∀ ⦃i j⦄, P.graph.Adj i j → g i = g j + 1 ∨ g j = g i + 1)

include h h₀ hg

theorem spectral_parity (j : J) : z 0 j = (-1:ℂ)^g j := by
  apply along_graph (p:=fun i => z 0 i = (-1:ℂ)^g i) P.preconnected (root:=root) _ _ j
  · rw [h.root_value,h₀,pow_zero]
  intro l k e hk
  rw [h.step e, hk,phase_zero (sub_ne_zero.mpr (h.gaps e))]
  rcases hg e with he | he
  · rw [he, pow_succ, mul_comm]
  rw [he, pow_succ]
  ring

theorem spectral_zero : (spectralGate h 0).R = P.op (fun j => Complex.I * (-1:ℂ)^g j) := by
  simp only [spectralGate, PairSpectrum.op,Finset.smul_sum,smul_smul,spectral_parity h g h₀ hg]

end Kpz.ThermalRegister
