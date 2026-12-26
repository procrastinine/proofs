import Kpz.Ballistic.CentralVariance
import Kpz.Ballistic.PolarGrowth

/-!
# Spin generators on a finite register

An auxiliary register may be a direct sum. The symmetry and response
identities only require the Hermitian generators and their Lie bracket,
so we state them without an irreducibility hypothesis.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

open Kpz.Yangian Kpz.ThermalOrder Kpz.ThermalCurrent.Reduction

variable {N d m : ℕ} {𝔤 : LieAlg N} {V : Rep 𝔤 (Fin d)}
    {D : Rep 𝔤 (Fin m)} {p q : Fin N → ℝ}

namespace Gaps

variable {α : Type} [Fintype α] [DecidableEq α]

def combination (T : Fin N → Mat α) (p : Fin N → ℝ) := ∑ b, (p b : ℂ) • T b

structure Generators (𝔤 : LieAlg N) (α : Type) [Fintype α] [DecidableEq α] where
  T : Fin N → Mat α
  herm : ∀ b, (T b)ᴴ = T b
  bracket : ∀ a v, combination T a * combination T v - combination T v * combination T a =
    Complex.I • combination T (lieBracket 𝔤 a v)

namespace Generators

def single [NeZero m] (D : Rep 𝔤 (Fin m)) : Generators 𝔤 (Fin m) :=
  ⟨D.T,D.herm,fun a v => act_bracket (V:=D) a v⟩

variable (U : Generators 𝔤 α)

abbrev act := combination U.T

lemma act_herm (p : Fin N → ℝ) : (U.act p)ᴴ = U.act p := by
  simp only [act,combination,conjTranspose_sum,conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal,U.herm]

lemma act_add (p q : Fin N → ℝ) : U.act (p + q) = U.act p + U.act q := by
  simp only [act,combination,Pi.add_apply,Complex.ofReal_add,add_smul,sum_add_distrib]

lemma act_smul (t : ℝ) (q : Fin N → ℝ) : U.act (t • q) = (t:ℂ) • U.act q := by
  simp only [act,combination,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,
    Finset.smul_sum,smul_smul]

lemma commute (h : lieBracket 𝔤 p q = 0) : Commute (U.act p) (U.act q) := by
  apply sub_eq_zero.mp
  rw [act,U.bracket,h]
  simp [combination]

end Generators
end Gaps

end Kpz.Ballistic
