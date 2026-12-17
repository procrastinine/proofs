import Kpz.ThermalCurrent.VertexQuadraticSum

/-!
# Compression to the eigenspaces of the auxiliary Casimir

Commutation with the sum of squares forces preservation of the
individual summands. A nearest-level operator and its adjoint become
nearest-level operators with the same inclusions after tensoring by
an identity.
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

variable (Q : Slices α ι s) (D : ∀ j, Mat (ι j)) (E F : ∀ j, Matrix (ι (j+1)) (ι j) ℂ)

lemma diag_star :
    (Q.diag D)ᴴ = Q.diag (fun j => (D j)ᴴ) := by
  simp only [diag,conjTranspose_sum,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.mul_assoc]

lemma diag_herm (hh : ∀ j, (D j)ᴴ = D j) : (Q.diag D)ᴴ = Q.diag D := by
  simp only [Q.diag_star,hh]

lemma diag_row (j : ℕ) : (Q.put j)ᴴ * Q.diag D = D j * (Q.put j)ᴴ := by
  have he := congrArg Matrix.conjTranspose (Q.diag_put (fun j => (D j)ᴴ) j)
  simpa only [conjTranspose_mul,conjTranspose_conjTranspose,Q.diag_star] using he

lemma preserves {X : Mat α} (c : ℕ → ℂ)
    (hi : Function.Injective c) (h : Commute (Q.diag (fun j => c j • 1)) X)
    (j : ℕ) (hj : j ≤ s) :
    X * Q.put j = Q.put j * ((Q.put j)ᴴ * X * Q.put j) := by
  apply Q.ext_left
  intro i _
  by_cases hij : i=j
  · subst i
    rw [← Matrix.mul_assoc _ (Q.put j),Q.iso _ hj,Matrix.one_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc _ (Q.put j),Q.orth i j hij,Matrix.zero_mul]
  have he := congrArg (fun Y => (Q.put i)ᴴ * Y * Q.put j) h.eq
  rw [← Matrix.mul_assoc,Q.diag_row,Matrix.smul_mul,Matrix.one_mul,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,
    Q.diag_put,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul,Matrix.mul_smul] at he
  exact (smul_eq_zero.mp (by rw [sub_smul,he,sub_self] :
      (c i - c j) • ((Q.put i)ᴴ * (X * Q.put j)) = 0)).resolve_left
    (sub_ne_zero.mpr (hi.ne hij))

lemma up_commute (h : ∀ j, E (j+1) * F j = F (j+1) * E j) :
    Commute (Q.up E) (Q.up F) := by
  apply Q.ext_right
  intro j _
  rw [Matrix.mul_assoc,Q.up_put,← Matrix.mul_assoc,Q.up_put,Matrix.mul_assoc,
    Matrix.mul_assoc (Q.up F),Q.up_put,← Matrix.mul_assoc (Q.up F),Q.up_put,
    Matrix.mul_assoc _ (F _),h]

lemma diag_up_down (ht : ∀ j, j+1 ≤ s → Commute (D (j+1)) (E j * (F j)ᴴ)) :
    Commute (Q.diag D) (Q.up E * (Q.up F)ᴴ) := by
  apply Q.ext_right
  intro j hj
  cases j with
  | zero => simp only [Matrix.mul_assoc,Q.down_zero,Q.diag_put,
      ← Matrix.mul_assoc _ (Q.put 0) (D 0),Matrix.mul_zero,Matrix.zero_mul]
  | succ j =>
    have he : Q.up E * (Q.up F)ᴴ * Q.put (j+1) = Q.put (j+1) * (E j * (F j)ᴴ) := by
      rw [Matrix.mul_assoc,Q.down_put _ _ hj,← Matrix.mul_assoc,Q.up_put,Matrix.mul_assoc]
    rw [Matrix.mul_assoc,he,← Matrix.mul_assoc,Q.diag_put,Matrix.mul_assoc,(ht j hj).eq,
      Matrix.mul_assoc (Q.up E * _),Q.diag_put,← Matrix.mul_assoc _ (Q.put _),he,
      Matrix.mul_assoc _ (E j * _)]

lemma diag_down_up (ht : ∀ j, Commute (D j) ((E j)ᴴ * F j)) :
    Commute (Q.diag D) ((Q.up E)ᴴ * Q.up F) := by
  have he (j : ℕ) (hj : j ≤ s) : ∃ X : Mat (ι j), Commute (D j) X ∧
      (Q.up E)ᴴ * Q.up F * Q.put j = Q.put j * X := by
    rcases hj.eq_or_lt with rfl|hj
    · exact ⟨0,Commute.zero_right _,by rw [Matrix.mul_assoc,Q.up_put,
        Q.stop (j+1) (by omega),Matrix.zero_mul,Matrix.mul_zero,Matrix.mul_zero]⟩
    exact ⟨_,ht j,by rw [Matrix.mul_assoc,Q.up_put,← Matrix.mul_assoc,
      Q.down_put _ _ hj,Matrix.mul_assoc]⟩
  apply Q.ext_right
  intro j hj
  obtain ⟨X,hX,h₀⟩ := he j hj
  rw [Matrix.mul_assoc,h₀,← Matrix.mul_assoc,Q.diag_put,Matrix.mul_assoc,hX.eq,
    Matrix.mul_assoc ((Q.up E)ᴴ * _),Q.diag_put,← Matrix.mul_assoc _ (Q.put _),h₀,
    Matrix.mul_assoc _ X]

def tensor (d : ℕ) : Slices (α × Fin d) (fun j => ι j × Fin d) s where
  put j := Q.put j ⊗ₖ 1
  iso j hj := by
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,Q.iso j hj,
      Matrix.one_mul,one_kronecker_one]
  orth i j hij := by
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,Q.orth i j hij,
      zero_kronecker]
  stop j hj := by rw [Q.stop j hj,zero_kronecker]
  complete := by
    simp only [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
      Matrix.one_mul,← sum_kron,Q.complete,one_kronecker_one]

lemma tensor_diag (Y : One d) :
    Q.diag D ⊗ₖ Y = (Q.tensor d).diag (fun j => D j ⊗ₖ Y) := by
  simp only [diag,tensor,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one,sum_kron]

lemma tensor_up (Y : One d) :
    Q.up E ⊗ₖ Y = (Q.tensor d).up (fun j => E j ⊗ₖ Y) := by
  simp only [up,tensor,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one,sum_kron]

end Slices
end Quadratic
end Kpz.ThermalCurrent
