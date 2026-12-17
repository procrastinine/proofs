import Kpz.YangianEnergy.Hamiltonian

/-!
# Local densities on different rings

Two representations of the algebra of observables that agree on
corresponding spins in an interval also agree on any logarithmic
transfer density supported by that interval. This makes it possible
to construct the same local interaction on rings of different sizes.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast
open scoped Kronecker Matrix.Norms.Operator ContDiff

namespace Kpz.Yangian

open Periodic

namespace Cells

variable {d m L M N : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

variable {α ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype α] [DecidableEq α]

/-- Apply a homomorphism on the physical space, keeping the register. -/
def extend (α : Type) [Fintype α] [DecidableEq α] (f : Mat ι →ₐ[ℂ] Mat κ) :
    PairM α ι →ₐ[ℂ] PairM α κ :=
  (kroneckerAlgEquiv α κ ℂ).toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id ℂ (Mat α)) f).comp
      (kroneckerAlgEquiv α ι ℂ).symm.toAlgHom)

lemma extend_kron (f : Mat ι →ₐ[ℂ] Mat κ) (X : Mat α) (Y : Mat ι) :
    extend α f (X ⊗ₖ Y) = X ⊗ₖ f Y := by
  simp only [extend, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, kroneckerAlgEquiv_symm_apply,
    kroneckerLinearEquiv_symm_kronecker, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    kroneckerAlgEquiv_apply, kroneckerLinearEquiv_tmul]

lemma extend_site (f : Mat ι →ₐ[ℂ] Mat κ) (X : Mat ι) :
    extend α f (siteHom α ι X) = siteHom α κ (f X) := by
  rw [siteHom_apply,extend_kron,siteHom_apply]

lemma tensor_loc (i : Fin L) (A B : One d) :
    thA i (A ⊗ₖ B) = A ⊗ₖ loc i B := by
  rw [thA_tensor, auxHom_apply, siteHom_apply, ← mul_kronecker_mul, mul_one, one_mul]

variable {f : ChainOp d L →ₐ[ℂ] Mat κ} {g : ChainOp d M →ₐ[ℂ] Mat κ}
    {i : Fin L} {j : Fin M}

lemma extend_agree (h : ∀ A, f (loc i A) = g (loc j A)) (X : Two d) :
    extend (Fin d) f (thA i X) = extend (Fin d) g (thA j X) := by
  rw [sum_two X]
  simp only [map_sum, map_smul, tensor_loc, extend_kron, h]

variable [NeZero L] [NeZero M] (Q : RationalSquare V)

def Agree (f : ChainOp d L →ₐ[ℂ] Mat κ) (g : ChainOp d M →ₐ[ℂ] Mat κ)
    (i : Fin L) (j : Fin M) (r : ℕ) : Prop :=
  ∀ k : ℕ, k < r → ∀ A, f (loc (i+k) A) = g (loc (j+k) A)

lemma moved_agree {r : ℕ} (h : Agree f g i j r) {n : ℕ} (hn : n < r) (u : ℝ) :
    extend (Fin d) f (Q.moved i n u) = extend (Fin d) g (Q.moved j n u) := by
  induction n with
  | zero =>
    rw [Q.moved_zero, Q.moved_zero]
    exact extend_agree (by simpa using h 0 hn) _
  | succ n ih =>
    rw [Q.moved_succ,Q.moved_succ,Q.placed_star,Q.placed_star]
    simp only [RationalSquare.placed, map_mul, ih (by omega), extend_agree (h (n+1) hn)]

variable [NeZero d]

lemma density_agree {r n : ℕ} (h : Agree f g i j r)
    (hn : n+2 ≤ r) (hL : r ≤ L) (hM : r ≤ M) (u : ℝ) :
    f (Q.density i n u) = g (Q.density j n u) := by
  apply siteHom_injective (α:=Fin d)
  rw [← extend_site, ← extend_site, Q.pure_density i (hn.trans hL),
    Q.pure_density j (hn.trans hM)]
  simp only [map_mul, exchangeAt, extend_agree (h (n+1) hn), moved_agree Q h (show n < r by omega)]

lemma densityAt_agree {r n : ℕ} (h : Agree f g i j r)
    (hn : n+2 ≤ r) (hL : r ≤ L) (hM : r ≤ M) :
    f (Q.densityAt n i) = g (Q.densityAt n j) := by
  have he := funext (density_agree Q h hn hL hM)
  have hd := congrArg (fun F => iteratedDeriv n F 0) he
  have hf := iterated_linear (f.toLinearMap.restrictScalars ℝ) (Q.smooth_density i n) n 0
  have hg := iterated_linear (g.toLinearMap.restrictScalars ℝ) (Q.smooth_density j n) n 0
  rw [RationalSquare.densityAt, RationalSquare.densityAt, map_smul, map_smul]
  exact congrArg (Complex.I • ·) (hf.symm.trans (hd.trans hg))

end Cells
end Kpz.Yangian
