import Kpz.Profile.WaveSutherland
import Kpz.Profile.ScatterOpticalVariance

/-!
# The commutator moment of two auxiliary spins

The two auxiliary registers carry independent normalized traces.
Orthogonality of the generators therefore reduces the squared
commutator norm to a Casimir identity on the physical site. The
ratio of the moments is exactly the auxiliary variance.
-/

noncomputable section
open Matrix Kpz.CurrentBound Kpz.Lax Kpz.Rows.Gate Kpz.LaxFamily
open scoped Kronecker ComplexConjugate

namespace Kpz.Profile.Cut.Contact

variable {ι κ β : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype β]

omit [DecidableEq ι] [DecidableEq κ] in
lemma trace_tensor (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    tauA (A ⊗ₖ B) = tauA A * tauA B := by
  rw [tauA,tauA,tauA,trace_kronecker,Fintype.card_prod,Nat.cast_mul,mul_inv]
  ring

private lemma trace_tensor_sum (A : β → Matrix ι ι ℂ) (B : β → Matrix κ κ ℂ) :
    normalizedHS (∑ i, A i ⊗ₖ B i)^2 =
      ∑ i, ∑ j, (tauA ((A i)ᴴ*A j) * tauA ((B i)ᴴ*B j)).re := by
  rw [normalizedHS_sq,conjTranspose_sum,Finset.sum_mul]
  simp only [Finset.mul_sum,conjTranspose_kronecker,← mul_kronecker_mul]
  simp_rw [← trace_tensor]
  simp only [tauA,trace_sum,Finset.mul_sum,Complex.re_sum]

lemma norm_tensor_left (A : β → Matrix ι ι ℂ) (B : β → Matrix κ κ ℂ)
    (c : ℝ) (h : ∀ i j, i ≠ j → tauA ((A i)ᴴ*A j) = 0)
    (hs : ∀ i, tauA ((A i)ᴴ*A i) = (c:ℂ)) :
    normalizedHS (∑ i, A i ⊗ₖ B i)^2 = c * ∑ i, normalizedHS (B i)^2 := by
  classical
  rw [trace_tensor_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i,hs,Complex.re_ofReal_mul,normalizedHS_sq]
  · intro j _ hj
    rw [h _ _ (Ne.symm hj),zero_mul,Complex.zero_re]
  · simp

lemma norm_tensor_right (A : β → Matrix ι ι ℂ) (B : β → Matrix κ κ ℂ)
    (c : ℝ) (h : ∀ i j, i ≠ j → tauA ((B i)ᴴ*B j) = 0)
    (hs : ∀ i, tauA ((B i)ᴴ*B i) = (c:ℂ)) :
    normalizedHS (∑ i, A i ⊗ₖ B i)^2 = c * ∑ i, normalizedHS (A i)^2 := by
  classical
  rw [trace_tensor_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i,hs,mul_comm,Complex.re_ofReal_mul,normalizedHS_sq]
  · intro j _ hj
    rw [h _ _ (Ne.symm hj),mul_zero,Complex.zero_re]
  · simp

lemma norm_real_smul (c : ℝ) (A : Matrix ι ι ℂ) :
    normalizedHS ((c:ℂ) • A)^2 = c^2*normalizedHS A^2 := by
  rw [normalizedHS_sq,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    smul_mul_smul_comm,← sq,← Complex.ofReal_pow,tauA_smul,Complex.re_ofReal_mul,normalizedHS_sq]

variable {n d : ℕ} {g : LieAlg n}

lemma tau_generator (A : Rep g ι) (i j : Fin n) :
    tauA ((A.T i)ᴴ * A.T j) = if i = j then (A.cT:ℂ) else 0 := by
  rw [A.herm]
  exact A.trace_orth i j

lemma norm_tensor_generator (A : Fin n → Matrix ι ι ℂ) (B : Rep g κ) :
    normalizedHS (∑ i, A i ⊗ₖ B.T i)^2 = B.cT * ∑ i, normalizedHS (A i)^2 :=
  norm_tensor_right A B.T B.cT (by intro i j h; rw [tau_generator,ite_eq_right h])
    (by intro i; rw [tau_generator,ite_eq_left rfl])

lemma norm_tensor_generator_mixed {η : Type} [Fintype η] [DecidableEq η]
    (A : Rep g ι) (D : Rep g η)
    (B : Fin n × Fin n → Matrix κ κ ℂ) :
    normalizedHS (∑ i, (A.T i.1 ⊗ₖ D.T i.2) ⊗ₖ B i)^2 =
      (A.cT*D.cT) * ∑ i, normalizedHS (B i)^2 := by
  apply norm_tensor_left (fun i : Fin n × Fin n => A.T i.1 ⊗ₖ D.T i.2) B
  · intro i j h
    rw [conjTranspose_kronecker,←mul_kronecker_mul,trace_tensor,tau_generator,tau_generator]
    split_ifs with h₁ h₂
    · exact (h (Prod.ext h₁ h₂)).elim
    all_goals simp
  · intro i
    rw [conjTranspose_kronecker,←mul_kronecker_mul,trace_tensor,tau_generator,tau_generator,
      ite_eq_left rfl,ite_eq_left rfl,Complex.ofReal_mul]

lemma norm_tensor_generator_pair (A : Rep g ι) (B : Fin n × Fin n → Matrix κ κ ℂ) :
    normalizedHS (∑ i, (A.T i.1 ⊗ₖ A.T i.2) ⊗ₖ B i)^2 =
      A.cT^2 * ∑ i, normalizedHS (B i)^2 := by
  simpa only [sq] using norm_tensor_generator_mixed A A B

lemma norm_commutator_sum (B : Rep g κ) :
    ∑ i : Fin n × Fin n, normalizedHS (B.T i.1 * B.T i.2 - B.T i.2 * B.T i.1)^2 =
      n * (g.Cadj * B.cT) := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  have he (j : Fin n) : ∑ i, normalizedHS (B.T i*B.T j-B.T j*B.T i)^2 = g.Cadj*B.cT := by
    have hx (i : Fin n) : normalizedHS (B.T i*B.T j-B.T j*B.T i)^2 =
        (tauA (B.T j*(B.T i*(B.T i*B.T j-B.T j*B.T i)-
          (B.T i*B.T j-B.T j*B.T i)*B.T i))).re := by
      rw [normalizedHS_sq,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,B.herm,B.herm,
        Matrix.sub_mul,Matrix.mul_sub (B.T j),tauA_sub,tauA_sub,
        Matrix.mul_assoc,Matrix.mul_assoc (B.T i),← Matrix.mul_assoc (B.T j) _ (B.T i)]
      unfold tauA
      rw [Matrix.trace_mul_comm (B.T i)]
    simp_rw [hx]
    have hv : (∑ i, (tauA (B.T j*(B.T i*(B.T i*B.T j-B.T j*B.T i)-
        (B.T i*B.T j-B.T j*B.T i)*B.T i))).re) = (tauA (B.T j * B.cas (B.T j))).re := by
      simp only [Rep.cas,Finset.mul_sum,tauA,trace_sum,Complex.re_sum]
    rw [hv,B.cas_T,Matrix.mul_smul,tauA_smul,Complex.re_ofReal_mul]
    have ht : tauA (B.T j * B.T j) = (B.cT:ℂ) := (B.trace_orth j j).trans (ite_eq_left rfl)
    rw [ht,Complex.ofReal_re]
  simp_rw [he]
  simp

end Kpz.Profile.Cut.Contact
