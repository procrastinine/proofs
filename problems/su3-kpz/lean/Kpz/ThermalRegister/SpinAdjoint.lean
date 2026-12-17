import Kpz.ThermalRegister.SpinResidualBound

/-!
# Transfer to the adjoint representation

On the adjoint basis the trace of a generator square is the adjoint
Casimir. Replacing a vector of operator coefficients with its physical
spin combination rescales the Hilbert--Schmidt norm by a fixed factor.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}

namespace Casimir

variable {e : Fin (Sec.k+1) → ℝ} {R : Gate α d}
  {J : Fin N → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} {c : ℝ}

variable [Nonempty α] [NeZero d] {B : Rep S.𝔤 (Fin N)}

def IsAdjoint {G : LieAlg N} (B : Rep G (Fin N)) : Prop :=
  ∀ a i j, B.T a i j = Complex.I * (G.f a j i:ℂ)

lemma adjoint_size (hb : IsAdjoint B) : N*B.cT = S.𝔤.Cadj := by
  unfold IsAdjoint at hb
  have hn := S.N_pos
  let b : Fin N := ⟨0, hn⟩
  have ht : trace ((B.T b)ᴴ * B.T b) = (S.𝔤.Cadj:ℂ) := by
    have he := S.𝔤.casimir b b
    rw [ite_eq_left rfl] at he
    rw [← he,Complex.ofReal_sum]
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,conjTranspose_apply,
      hb,star_mul',Complex.star_def,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_sum,
      Complex.ofReal_mul]
    refine sum_congr rfl fun c _ => sum_congr rfl fun a _ => ?_
    rw [S.𝔤.f_anti b c, Complex.ofReal_neg]
    ring_nf
    simp [Complex.I_sq]
  rw [B.herm] at ht
  have he := B.trace_orth b b
  rw [ntr,Fintype.card_fin,ht,ite_eq_left rfl] at he
  have hn' : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,← he,mul_inv_cancel_left₀ hn']

theorem spin_synthesis {β : Type} [Fintype β] [DecidableEq β]
    (D : Rep S.𝔤 β) (U : Fin N → Matrix α α ℂ) :
    hn (∑ a, U a ⊗ₖ D.T a)^2 =
      Fintype.card β * D.cT * ∑ a, hn (U a)^2 := by
  rw [hn_sq,conjTranspose_sum,trace_eq_card_mul_trR,← Complex.ofReal_natCast,
    Complex.re_ofReal_mul,mul_assoc]
  simp only [conjTranspose_kronecker,D.herm,Finset.sum_mul,Finset.mul_sum,trR_sum,
    trR_kron_mul_kron,D.trace_orth,ite_smul,zero_smul,sum_ite_eq',mem_univ,ite_true,
    Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,Complex.re_sum,Complex.re_ofReal_mul,hn_sq]

lemma adjoint_gradient (hb : IsAdjoint B) (A : Rep S.𝔤 α) (Y : Matrix α α ℂ)
    (hy : A.cas Y = (c:ℂ) • Y) :
    hn (adM (pairX A B) (auxHom α _ Y))^2 = S.𝔤.Cadj*c*hn Y^2 := by
  have he : adM (pairX A B) (auxHom α _ Y) = ∑ a, adM (A.T a) Y ⊗ₖ B.T a := by
    simp only [ad_apply,pairX,Finset.sum_mul,Finset.mul_sum,auxHom_apply,← mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul,sub_kron,sum_sub_distrib]
  rw [he,spin_synthesis (S:=S),Fintype.card_fin,adjoint_size hb,sum_inner A Y hy,mul_assoc]

def expand (S : Setting N d) (U : PairM α (Fin N)) (b : Fin N) :=
  ∑ a, blkM U a b ⊗ₖ S.V.T a

lemma expand_norm (S : Setting N d) (U : PairM α (Fin N)) :
    ∑ b, hn (expand S U b)^2 = (d:ℝ)*S.V.cT*hn U^2 := by
  simp only [expand,spin_synthesis (S:=S),Fintype.card_fin,← Finset.mul_sum]
  rw [hn_sq_blkM U,sum_comm]

lemma expand_ad (S : Setting N d) (U : PairM α (Fin N)) (Y : Matrix α α ℂ) (b : Fin N) :
    adM (expand S U b) (auxHom α _ Y) = expand S (adM U (auxHom α _ Y)) b := by
  simp only [expand,ad_apply,auxHom_apply,Finset.sum_mul,Finset.mul_sum,
    ← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,blkM_sub,blkM_kron_mul,blkM_mul_kron,
    sub_kron,sum_sub_distrib]

lemma expand_kron (S : Setting N d) (U : Matrix α α ℂ) (D : One N) (b : Fin N) :
    expand S (U ⊗ₖ D) b = U ⊗ₖ ∑ a, D a b • S.V.T a := by
  simp only [expand,blkM_kron,smul_kronecker,kron_sum,kronecker_smul]

lemma expand_sum {J : Type} [Fintype J] (S : Setting N d)
    (U : J → PairM α (Fin N)) (b : Fin N) :
    expand S (∑ j, U j) b = ∑ j, expand S (U j) b := by
  simp only [expand,blkM_sum,sum_kron]
  exact sum_comm

end Casimir

end Kpz.ThermalRegister
