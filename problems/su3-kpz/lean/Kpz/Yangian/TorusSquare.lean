import Kpz.Yangian.TorusScale
import Kpz.Yangian.RationalSquare

/-!
# Returning a regular square to the original Lie metric

The projections are unchanged. The inverse metric rescales both
the Casimir differences and the rapidity in the edge equation.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.RootConstruction

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J : Type} [Fintype I] [Fintype J]

namespace Rescale

variable {t : ℝ} (ht : t ≠ 0)

lemma invariant_back {X : Two d} (hi : Invariant (representation V ht) X) : Invariant V X := by
  intro a
  have h := hi a
  rw [spin,smul_kronecker,kronecker_smul,← smul_add,mul_smul_comm,smul_mul_assoc] at h
  exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr ht) h

variable (S : TensorSquare (representation V ht) J)

def square : TensorSquare V J where
  P := S.P
  C j := S.C j / t^2
  shift := S.shift / t^2
  ε := S.ε
  complete := S.complete
  herm := S.herm
  nonzero := S.nonzero
  idem := S.idem
  orth := S.orth
  swap := S.swap
  inv j := invariant_back ht (S.inv j)
  casimir j := by
    have he := S.casimir j
    rw [coupled,smul_mul_assoc] at he
    apply smul_right_injective _ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ht))
    dsimp only
    rw [he,smul_smul]
    congr 1
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1
    field_simp

lemma edge {j k : J} (he : (square ht S).pair.graph.Adj j k) : S.pair.graph.Adj j k := by
  obtain ⟨hne,a,ha⟩ := he
  refine ⟨hne,a,?_⟩
  have e : pairY (representation V ht) (representation V ht) a = (t:ℂ) • pairY V V a := by
    rw [pairY,siteL,siteR,spin,smul_kronecker,kronecker_smul,← smul_sub]
    rfl
  rw [e,mul_smul_comm,smul_mul_assoc]
  exact smul_ne_zero (Complex.ofReal_ne_zero.mpr ht) ha

lemma scale_x (j : J) : S.pair.x j = t^2 * (square ht S).pair.x j := by
  change (S.C j-S.shift)/2 = t^2*((S.C j/t^2 - S.shift/t^2)/2)
  field_simp

def original (Q : RationalSquare (representation V ht)) : RationalSquare V where
  size := Q.size
  S := square ht Q.S
  root := Q.root
  z u := Q.z (t^2*u)
  symmetric := Q.symmetric
  labels := by
    refine ⟨?_,fun u => Q.labels.root_value _,?_⟩
    · intro j k he hj
      refine Q.labels.gaps (edge ht _ he) ?_
      rw [scale_x ht _ j,scale_x ht _ k,hj]
    intro u j k he
    have hh := Q.labels.ratios (t^2*u) (edge ht Q.S he)
    rw [scale_x ht _ j,scale_x ht _ k] at hh
    simp only [Complex.ofReal_mul, Complex.ofReal_pow] at hh
    apply mul_left_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ht))
    convert hh using 1 <;> ring

lemma original_gate (Q : RationalSquare (representation V ht)) (u : ℝ) :
    (original ht Q).R u = Q.R (t^2*u) := rfl

end Rescale
end Kpz.Yangian.RootConstruction
