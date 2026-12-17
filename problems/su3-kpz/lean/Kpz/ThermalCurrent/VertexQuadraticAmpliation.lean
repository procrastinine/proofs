import Kpz.ThermalCurrent.VertexQuadraticConnected

/-!
# Adding a physical site to the direct sum

The diagonal coupling restricts to each summand tensored by the
physical spin. The off-diagonal coupling has just the contracted
transition and its adjoint as entries.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

namespace Quadratic

variable {ι : ℕ → Type} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]

namespace Slices

variable (Q : Slices α ι s) (A : ∀ j, Rep G (ι j))
    (D : ∀ j, Fin N → Matrix (ι (j+1)) (ι j) ℂ)

lemma tensor_spin (V : Rep G (Fin d)) (h : ℝ) :
    shift V (Q.total A) h =
      (Q.tensor d).diag (fun j => shift V (A j).T h) := by
  apply (Q.tensor d).ext_right
  intro j _
  rw [shift,(Q.tensor d).diag_put,shift]
  simp only [coupling,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_add,
    Matrix.mul_smul,Matrix.mul_one,Matrix.sum_mul,Matrix.mul_sum,tensor,
    ← mul_kronecker_mul,Q.total_put]

def joined (E : ∀ j, Matrix (ι (j+1)) (ι j) ℂ) :=
  Q.up E + (Q.up E)ᴴ

lemma tensor_link (V : Rep G (Fin d)) :
    coupling V (Q.link D) =
      (Q.tensor d).joined (fun j => ∑ a, D j a ⊗ₖ V.T a) := by
  have he : (∑ a, Q.raiseOp D a ⊗ₖ V.T a) =
      (Q.tensor d).up (fun j => ∑ a, D j a ⊗ₖ V.T a) := by
    apply (Q.tensor d).ext_right
    intro j _
    rw [(Q.tensor d).up_put]
    simp only [Matrix.sum_mul,Matrix.mul_sum,tensor,← mul_kronecker_mul,
      Matrix.one_mul,Matrix.mul_one,Q.raise_put]
  rw [joined,← he]
  simp only [coupling,link,add_kronecker,sum_add_distrib,conjTranspose_sum,
    conjTranspose_kronecker,V.herm]

lemma no_pair [∀ j, Nonempty (ι j)] (hi : Function.Injective (fun j => (N:ℝ)*(A j).cT))
    (hh : ∀ j, ∀ X : PairM (ι j) (Fin d),
      shift V (A j).T h * X + X * shift V (A j).T h = 0 → X = 0)
    (X : PairM α (Fin d)) (hc : Commute (cas (Q.total A) ⊗ₖ (1 : One d)) X)
    (he : shift V (Q.total A) h * X + X * shift V (Q.total A) h = 0) :
    X = 0 := by
  rw [Q.casimir,Q.tensor_diag] at hc
  simp only [smul_kronecker,one_kronecker_one] at hc
  rw [Q.tensor_spin] at he
  apply (Q.tensor d).ext_right
  intro j hj
  have hs := (Q.tensor d).preserves _
    (fun i k ht => hi (Complex.ofReal_injective ht)) hc j hj
  have h₀ := congrArg (fun M => ((Q.tensor d).put j)ᴴ * M * (Q.tensor d).put j) he
  rw [Matrix.mul_add,Matrix.add_mul,← Matrix.mul_assoc,(Q.tensor d).diag_row,
    Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,
    (Q.tensor d).diag_put,Matrix.mul_zero,Matrix.zero_mul] at h₀
  rw [hs,hh j (((Q.tensor d).put j)ᴴ * X * (Q.tensor d).put j) (by simp only [Matrix.mul_assoc] at h₀ ⊢; exact h₀),
    Matrix.mul_zero,Matrix.zero_mul]

end Slices
end Quadratic
end Kpz.ThermalCurrent
