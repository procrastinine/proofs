import Kpz.ThermalCurrent.VertexQuadraticAction

/-!
# Scalar commutant of the two vector families

Since the Casimirs are distinct, an operator commuting with all
spin generators is scalar on each summand. Commutation with a
nonzero component of each neighboring transition then forces the
scalar to be independent of the summand.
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

lemma link_component (a : Fin N) (j : ℕ) (hj : j < s) :
    (Q.put (j+1))ᴴ * Q.link D a * Q.put j = D j a := by
  rw [link,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc,Q.raise_put,
    ← Matrix.mul_assoc,Q.iso _ hj,Matrix.one_mul]
  have he : (Q.put (j+1))ᴴ * (Q.raiseOp D a)ᴴ * Q.put j = 0 := by
    rw [← conjTranspose_mul,Q.raise_put,conjTranspose_mul,Matrix.mul_assoc,
      Q.orth (j+2) j (by omega),Matrix.mul_zero]
  rw [he,add_zero]

variable [∀ j, Nonempty (ι j)]

omit [∀ j, Nonempty (ι j)] in
lemma diagonal_scalar {X : Mat α} (ht : ∀ a, Commute X (Q.total A a)) (j : ℕ) :
    ∃ z : ℂ, (Q.put j)ᴴ * X * Q.put j = z • 1 := by
  apply (A j).irred
  intro a
  have he := congrArg (fun Y => (Q.put j)ᴴ * Y * Q.put j) (ht a).eq
  rw [Matrix.mul_assoc,Matrix.mul_assoc,Q.total_put,← Matrix.mul_assoc _ X,
    ← Matrix.mul_assoc _ (Q.put j),← Matrix.mul_assoc (Q.put j)ᴴ (Q.total A a),
    total,Q.diag_row,Matrix.mul_assoc ((A j).T a),Matrix.mul_assoc ((A j).T a)] at he
  exact he

lemma scalar_action {X : Mat α} (ht : ∀ a, Commute X (Q.total A a))
    (hi : Function.Injective (fun j => (N:ℝ)*(A j).cT)) :
    ∃ z : ℕ → ℂ, ∀ j, j ≤ s → X * Q.put j = z j • Q.put j := by
  have hh : Commute (cas (Q.total A)) X := by
    show cas (Q.total A) * X = X * cas (Q.total A)
    rw [cas,Finset.sum_mul,Finset.mul_sum]
    exact sum_congr rfl fun a _ => ((ht a).mul_right (ht a)).eq.symm
  rw [Q.casimir] at hh
  choose z hz using Q.diagonal_scalar A ht
  refine ⟨z,fun j hj => ?_⟩
  rw [Q.preserves _ (fun i k he => hi (Complex.ofReal_injective he)) hh j hj,
    hz,Matrix.mul_smul,Matrix.mul_one]

theorem connected (hi : Function.Injective (fun j => (N:ℝ)*(A j).cT))
    (hd : ∀ j, j < s → ∃ a, D j a ≠ 0)
    (X : Mat α) (ht : ∀ a, Commute X (Q.total A a)) (hj : ∀ a, Commute X (Q.link D a)) :
    ∃ z : ℂ, X = z • 1 := by
  obtain ⟨z,hz⟩ := Q.scalar_action A ht hi
  have ht' (a : Fin N) : Commute Xᴴ (Q.total A a) := by
    have he := congrArg Matrix.conjTranspose (ht a).eq.symm
    rwa [conjTranspose_mul,conjTranspose_mul,Q.total_herm] at he
  obtain ⟨w,hw⟩ := Q.scalar_action A ht' hi
  have hy (j : ℕ) (hjs : j ≤ s) : (Q.put j)ᴴ * X = z j • (Q.put j)ᴴ := by
    have he := congrArg Matrix.conjTranspose (hw j hjs)
    rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_smul] at he
    have hc := congrArg (· * Q.put j) he
    rw [Matrix.mul_assoc,hz _ hjs,Matrix.mul_smul,Matrix.smul_mul,Q.iso _ hjs] at hc
    rw [he,← smul_left_injective ℂ one_ne_zero hc]
  have he (j : ℕ) (hjs : j < s) : z (j+1) = z j := by
    obtain ⟨a,ha⟩ := hd _ hjs
    have hh := congrArg (fun Y => (Q.put (j+1))ᴴ * Y * Q.put j) (hj a).eq
    rw [← Matrix.mul_assoc,hy _ hjs,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_assoc
        (Q.put (j+1))ᴴ (Q.link D a * X),Matrix.mul_assoc _ X,
      hz _ hjs.le,Matrix.mul_smul,Matrix.mul_smul,← Matrix.mul_assoc,
      Q.link_component _ _ _ hjs] at hh
    exact smul_left_injective ℂ ha hh
  have hsame (j : ℕ) (hjs : j ≤ s) : z j = z 0 := by
    induction j with
    | zero => rfl
    | succ j ih => exact (he j hjs).trans (ih (by omega))
  refine ⟨z 0,Q.ext_right ?_⟩
  exact fun j hh => by rw [hz j hh,hsame j hh,Matrix.smul_mul,Matrix.one_mul]

end Slices
end Quadratic
end Kpz.ThermalCurrent
