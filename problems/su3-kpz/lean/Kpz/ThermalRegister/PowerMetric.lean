import Kpz.ThermalRegister.CanonicalAdjoint
import Kpz.ThermalCurrent.VertexRootBlocks

/-!
# Trace normalization of a compressed representation

On a simple Lie algebra every trace form of Hermitian generators
with the given brackets is proportional to the fixed invariant
metric. This also applies to the restriction of a tensor product
to an irreducible summand, with an initially unknown index.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalCurrent Kpz.CurrentBound
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister.Casimir

variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin n)} {S : Setting N d}

open Kpz.ThermalCurrent.Reduction

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {T : Fin N → Matrix ι ι ℂ} {P : Matrix ι ι ℂ}

def HasBrackets (G : LieAlg N) (T : Fin N → Matrix ι ι ℂ) : Prop :=
  ∀ b c, T b * T c - T c * T b = Complex.I • ∑ e, (G.f b c e:ℂ) • T e

def traceForm (T : Fin N → Matrix ι ι ℂ) : One N :=
  Matrix.of fun a b => ntr (T a * T b)

lemma traceForm_comm (ht : HasBrackets G T) (b : Fin N) :
    traceForm T * adjointT G b = adjointT G b * traceForm T := by
  ext a c
  have hr : (traceForm T * adjointT G b) a c = ntr (T a * adM (T b) (T c)) := by
    rw [Matrix.mul_apply,ad_apply,ht]
    simp only [traceForm,Matrix.of_apply,adjointT_apply,mul_smul_comm,Finset.mul_sum,
      ntr_smul,ntr_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [hr,← neg_eq_iff_eq_neg.mpr (ntr_ad (T b) (T a) (T c)),Matrix.mul_apply,ad_apply,ht]
  simp only [traceForm,Matrix.of_apply,adjointT_apply,smul_mul_assoc,Finset.sum_mul,
    ntr_smul,ntr_sum,Finset.mul_sum,← Finset.sum_neg_distrib]
  exact sum_congr rfl fun i _ => by rw [G.f_anti23 b a i,Complex.ofReal_neg]; ring

lemma trace_index (ht : HasBrackets G T) (hh : ∀ a, (T a)ᴴ=T a) :
    ∃ c : ℝ, ∀ a b, ntr (T a * T b) = if a=b then (c:ℂ) else 0 := by
  obtain ⟨z,hz⟩ := adjointT_irred _ _ (traceForm_comm ht)
  refine ⟨z.re,fun a b => ?_⟩
  have he : ntr (T a * T b) = if a=b then z else 0 := by
    change traceForm T a b = _
    rw [hz,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
  by_cases hab : a=b
  · subst b
    rw [ite_eq_left rfl] at he ⊢
    have hr := ntr_conjTranspose (T a * T a)
    rw [conjTranspose_mul,hh,he,Complex.star_def] at hr
    exact he.trans (Complex.conj_eq_iff_re.mp hr.symm).symm
  rw [he,ite_eq_right hab,ite_eq_right hab]

end Kpz.ThermalRegister.Casimir
