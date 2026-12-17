import Kpz.Yangian.TorusSquare

/-!
# Moving a specified rational square to a rescaled Lie metric
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.RootConstruction.Rescale

variable {N d L n m : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {J : Type} [Fintype J] {t : ℝ} (ht : t ≠ 0) (Q : RationalSquare V)

def forwardSquare (S : TensorSquare V J) : TensorSquare (representation V ht) J where
  P := S.P
  C j := t^2 * S.C j
  shift := t^2 * S.shift
  ε := S.ε
  complete := S.complete
  herm := S.herm
  nonzero := S.nonzero
  idem := S.idem
  orth := S.orth
  swap := S.swap
  inv j := invariant ht (S.inv j)
  casimir j := by
    rw [coupled,smul_mul_assoc,S.casimir,smul_smul,← mul_sub,← Complex.ofReal_pow,
      ← Complex.ofReal_mul,mul_div_assoc]

lemma forward_edge (S : TensorSquare V J) {j k : J}
    (he : (forwardSquare ht S).pair.graph.Adj j k) : S.pair.graph.Adj j k := by
  obtain ⟨hne,a,ha⟩ := he
  refine ⟨hne,a,fun h => ha ?_⟩
  have e : pairY (representation V ht) (representation V ht) a = (t:ℂ) • pairY V V a := by
    rw [pairY,siteL,siteR,spin,smul_kronecker,kronecker_smul,← smul_sub]
    rfl
  rw [e,mul_smul_comm,smul_mul_assoc]
  exact (congrArg ((t:ℂ) • ·) h).trans (smul_zero _)

lemma forward_x (S : TensorSquare V J) (j : J) :
    (forwardSquare ht S).pair.x j = t^2 * S.pair.x j := by
  change (t^2 * S.C j-t^2 * S.shift)/2 = t^2*((S.C j-S.shift)/2)
  ring

def forward : RationalSquare (representation V ht) where
  size := Q.size
  S := forwardSquare ht Q.S
  root := Q.root
  z u := Q.z ((t^2)⁻¹ * u)
  symmetric := Q.symmetric
  labels := by
    refine ⟨?_,fun u => Q.labels.root_value _,?_⟩
    · intro j k he hj
      refine Q.labels.gaps (forward_edge ht _ he) ?_
      rw [forward_x,forward_x] at hj
      exact mul_left_cancel₀ (pow_ne_zero 2 ht) hj
    intro u j k he
    have hh := Q.labels.ratios ((t^2)⁻¹*u) (forward_edge ht Q.S he)
    rw [forward_x,forward_x]
    simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_inv] at hh ⊢
    have h := Complex.ofReal_ne_zero.mpr ht
    convert congrArg (fun z => (t:ℂ)^2*z) hh using 1 <;> field_simp

lemma forward_gate (u : ℝ) : (forward ht Q).R u = Q.R ((t^2)⁻¹ * u) := rfl

end Kpz.Yangian.RootConstruction.Rescale
