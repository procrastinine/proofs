import Kpz.Yangian.CasimirShift

/-!
# Changing the normalization of the invariant form

A common rescaling of the Hermitian generators multiplies each
structure constant by the same factor. Both the adjoint Casimir and
the coupling of two spins therefore acquire its square.
-/

noncomputable section

open Matrix Finset
open scoped Kronecker ComplexConjugate

namespace Kpz.LaxFamily

variable {N : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def LieAlg.scale (G : LieAlg N) (r : ℝ) (hr : r ≠ 0) : LieAlg N where
  f b c e := r * G.f b c e
  f_anti b c e := by rw [G.f_anti,mul_neg]
  f_cyc b c e := by rw [G.f_cyc]
  Cadj := r^2 * G.Cadj
  Cadj_pos := mul_pos (sq_pos_of_ne_zero hr) G.Cadj_pos
  casimir c g := by
    have he (x y : ℝ) : r * x * (r*y) = r^2 * (x*y) := by ring
    simp only [he,← Finset.mul_sum,G.casimir,mul_ite,mul_zero]
  simple S hs := by
    apply G.simple S
    intro b v hv
    have ht := S.smul_mem r⁻¹ (hs b v hv)
    simpa only [mul_assoc,← Finset.mul_sum,Pi.smul_def,smul_eq_mul,
      inv_mul_cancel_left₀ hr] using ht

variable {G : LieAlg N}

def Rep.scale (A : Rep G ι) (r : ℝ) (hr : r ≠ 0) : Rep (G.scale r hr) ι where
  T b := (r : ℂ) • A.T b
  herm b := by simp [A.herm]
  comm b c := by
    simp only [LieAlg.scale,Complex.ofReal_mul,smul_mul_assoc,mul_smul_comm,← smul_sub,
      A.comm,smul_smul,Finset.smul_sum]
    exact sum_congr rfl fun e _ => by ring_nf
  irred M hm := by
    apply A.irred M
    intro b
    have he := hm b
    rw [smul_mul_assoc,mul_smul_comm] at he
    exact (smul_right_injective _ (Complex.ofReal_ne_zero.mpr hr)) he
  cT := r^2 * A.cT
  trace_orth b c := by
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,ntr_smul,A.trace_orth]
    simp [mul_ite,sq]

end Kpz.LaxFamily

namespace Kpz.Yangian

open Kpz.LaxFamily

variable {N : ℕ} {G : LieAlg N} {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

theorem pairX_scale (A : Rep G ι) (B : Rep G κ) (r : ℝ) (hr : r ≠ 0) :
    pairX (A.scale r hr) (B.scale r hr) = (r : ℂ)^2 • pairX A B := by
  simp only [pairX,Rep.scale,smul_kronecker,kronecker_smul,smul_smul,
    Finset.smul_sum,sq]

/-- Pass from trace lengths squared one half to trace lengths squared one. -/
def unitScale (A : Rep G ι) := A.scale (Real.sqrt 2) (by positivity)

lemma pairX_unitScale (A : Rep G ι) (B : Rep G κ) :
    pairX (unitScale A) (unitScale B) = (2 : ℂ) • pairX A B := by
  rw [unitScale,unitScale,pairX_scale,← Complex.ofReal_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

end Kpz.Yangian
