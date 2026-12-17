import Kpz.Yangian.TorusRealForm

/-!
# A trace-dual basis for the whole on-site Lie algebra

Diagonalizing the adjoint representation shows that the normalized
Cartan and root vectors span the Lie image. Orthogonality converts
the spanning statement to a reconstruction identity, without a
dimension formula for any particular group.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.RootConstruction

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

namespace Torus

variable {C : Torus V r} {w v : Fin r → ℝ} {X Y : One d}

def projection (C : Torus V r) (X : One d) := ∑ i, ntr (C.H i * X) • C.H i

lemma projection_mem (C : Torus V r) (X : One d) : C.projection X ∈ lieImage V :=
  (lieImage V).sum_mem fun i _ => (lieImage V).smul_mem _ (C.cartan i)

lemma projection_trace (C : Torus V r) (X : One d) (a : Fin r) :
    ntr (C.H a * C.projection X) = (V.cT : ℂ) * ntr (C.H a * X) := by
  simp only [projection,Finset.mul_sum,ntr_sum,mul_smul_comm,ntr_smul,C.orth,
    mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
  rw [mul_comm]

lemma projection_eq (hV : V.cT ≠ 0) (h : C.Eigen 0 X) :
    C.projection X = (V.cT:ℂ) • X := by
  apply sub_eq_zero.mp
  apply C.zero hV ((lieImage V).sub_mem (C.projection_mem X) ((lieImage V).smul_mem _ h.mem))
  · intro a
    rw [map_sub,map_smul,(eigen_zero_iff.mp h).2,smul_zero,sub_zero]
    simp only [projection,map_sum,map_smul,C.abelian,smul_zero,Finset.sum_const_zero]
  intro i
  rw [mul_sub,ntr_sub,C.projection_trace,mul_smul_comm,ntr_smul,sub_self]

lemma UnitRoot.adj (h : C.UnitRoot w X) : C.UnitRoot (-w) Xᴴ :=
  ⟨h.toEigen.adj,by rw [conjTranspose_conjTranspose,ntr_mul_comm,h.unit]⟩

namespace Chamber

variable {D : C.Chamber} {i j : D.Positive}

namespace Seeds

variable (B : Seeds D)

lemma orth_H (a : Fin r) (i : D.Positive) : ntr (C.H a * B.E i) = 0 := by
  have he := (C.eigen_H a).orth (B.unit i).toEigen (D.nonzero i).symm
  rwa [C.herm] at he

lemma orth_H_adj (a : Fin r) (i : D.Positive) : ntr (C.H a * (B.E i)ᴴ) = 0 := by
  have he := (C.eigen_H a).orth (B.unit i).toEigen.adj (Ne.symm (neg_ne_zero.mpr (D.nonzero i)))
  rwa [C.herm] at he

lemma orth_E (i j : D.Positive) : ntr (B.E i * B.E j) = 0 := by
  have hd : -i.val ≠ j.val := by
    intro e
    have hp := j.prop.2
    rw [← e,dotProduct_neg,neg_pos] at hp
    exact hp.not_ge i.prop.2.le
  have he := (B.unit i).toEigen.adj.orth (B.unit j).toEigen hd
  rwa [conjTranspose_conjTranspose] at he

lemma orth_adj (i j : D.Positive) : ntr ((B.E i)ᴴ * (B.E j)ᴴ) = 0 := by
  rw [← conjTranspose_mul,ntr_conjTranspose,B.orth_E,star_zero]

lemma orth [DecidableEq D.Positive] (i j : D.Positive) :
    ntr ((B.E i)ᴴ * B.E j) = if i = j then (V.cT:ℂ) else 0 := by
  split
  · subst j; exact (B.unit i).unit
  next h => exact (B.unit i).toEigen.orth (B.unit j).toEigen (mt Subtype.ext h)

lemma separates {X : One d} (hm : X ∈ lieImage V) (hh : ∀ a, ntr (C.H a * X) = 0)
    (hp : ∀ i, ntr ((B.E i)ᴴ * X) = 0) (hn : ∀ i, ntr (B.E i * X) = 0) : X = 0 := by
  have h (w : Fin r → ℝ) (Y : One d) (hy : C.Eigen w Y) : ntr (Yᴴ * X) = 0 := by
    by_cases h0 : Y = 0
    · rw [h0,conjTranspose_zero,zero_mul,ntr_eq_zero_of_trace _ (trace_zero _ _)]
    by_cases he : w = 0
    · subst w
      have ht := projection_eq D.cpos.ne' hy
      have ht' := congrArg (fun Z => ntr (Zᴴ * X)) ht
      simp only [projection,conjTranspose_sum,conjTranspose_smul,C.herm,
        Finset.sum_mul,smul_mul_assoc,ntr_sum,ntr_smul,hh,mul_zero,
        Finset.sum_const_zero,Complex.star_def,Complex.conj_ofReal] at ht'
      exact (mul_eq_zero.mp ht'.symm).resolve_left (Complex.ofReal_ne_zero.mpr D.cpos.ne')
    rcases D.signs ⟨_,hy,h0⟩ he with ⟨i,rfl⟩|⟨i,rfl⟩
    · rw [(B.unit i).spans D.cpos.ne' he hy,conjTranspose_smul,
        smul_mul_assoc,ntr_smul,hp,mul_zero]
    rw [(B.unit i).adj.spans D.cpos.ne' he hy,conjTranspose_smul,
      conjTranspose_conjTranspose,smul_mul_assoc,ntr_smul,hn,mul_zero]
  obtain ⟨J,_,ω,hω⟩ := C.decomposition D.cpos.ne'
  obtain ⟨Z,hz,he⟩ := hω X hm
  have hu : ntr (Xᴴ * X) = 0 := by
    calc
      _ = ntr ((∑ j, Z j)ᴴ * X) := congrArg (fun Y => ntr (Yᴴ * X)) he
      _ = _ := by
        rw [conjTranspose_sum,Finset.sum_mul,ntr_sum]
        exact Finset.sum_eq_zero fun j _ => h _ _ (hz j)
  exact eq_zero_of_re_ntr_conjTranspose_mul_self _ (by rw [hu]; rfl)

theorem reconstruction {X : One d} (hm : X ∈ lieImage V) :
    (V.cT:ℂ) • X = C.projection X +
      ∑ i, (ntr ((B.E i)ᴴ * X) • B.E i + ntr (B.E i * X) • (B.E i)ᴴ) := by
  classical
  apply sub_eq_zero.mp
  apply B.separates
  · exact (lieImage V).sub_mem ((lieImage V).smul_mem _ hm)
      ((lieImage V).add_mem (C.projection_mem X) ((lieImage V).sum_mem fun i _ =>
        (lieImage V).add_mem ((lieImage V).smul_mem _ (B.unit i).mem)
          ((lieImage V).smul_mem _ (B.unit i).toEigen.adj.mem)))
  · intro a
    simp only [mul_sub,ntr_sub,mul_add,ntr_add,C.projection_trace,Finset.mul_sum,
      ntr_sum,mul_smul_comm,ntr_smul,B.orth_H,B.orth_H_adj,mul_zero,add_zero,
      Finset.sum_const_zero,sub_self]
  · intro j
    simp only [mul_sub,ntr_sub,mul_add,ntr_add,projection,Finset.mul_sum,
      ntr_sum,mul_smul_comm,ntr_smul,fun a => ntr_mul_comm (B.E j)ᴴ (C.H a),
      B.orth_H_adj,B.orth_adj,B.orth,mul_ite,mul_zero,add_zero,zero_add,
      Finset.sum_const_zero,Finset.sum_ite_eq,mem_univ,↓reduceIte]
    rw [mul_comm,sub_self]
  intro j
  simp only [mul_sub,ntr_sub,mul_add,ntr_add,projection,Finset.mul_sum,
    ntr_sum,mul_smul_comm,ntr_smul,fun a => ntr_mul_comm (B.E j) (C.H a),
    fun i => ntr_mul_comm (B.E j) (B.E i)ᴴ,
    B.orth_H,B.orth_E,B.orth,mul_ite,mul_zero,zero_add,Finset.sum_const_zero,
    Finset.sum_ite_eq',mem_univ,↓reduceIte]
  rw [mul_comm,sub_self]

lemma generator_resolution (L M : One d) (hM : M ∈ lieImage V) :
    ∑ b, (ntr (M * V.T b) • L) ⊗ₖ V.T b = (V.cT:ℂ) • (L ⊗ₖ M) := by
  have he : ∑ b, ntr (M * V.T b) • V.T b = (V.cT:ℂ) • M := by
    obtain ⟨v,rfl⟩ := hM
    simp only [fun b => ntr_mul_comm (V.lc v) (V.T b),V.ntr_T_lc]
    rw [V.lc_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [smul_smul,mul_comm]
  simp only [smul_kronecker,← kronecker_smul,← kron_sum,he]

theorem dual_basis : coupling V = (∑ a, C.H a ⊗ₖ C.H a) +
    ∑ i, (B.E i ⊗ₖ (B.E i)ᴴ + (B.E i)ᴴ ⊗ₖ B.E i) := by
  apply smul_right_injective _ (Complex.ofReal_ne_zero.mpr D.cpos.ne')
  simp only [coupling,Finset.smul_sum,← smul_kronecker,smul_add]
  simp_rw [fun b => B.reconstruction (spin_mem V b)]
  simp only [projection,add_kronecker,sum_kron,Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => by rw [generator_resolution _ _ (C.cartan a),smul_kronecker]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by
      rw [generator_resolution _ _ (B.unit i).toEigen.adj.mem,smul_kronecker]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by
    rw [generator_resolution _ _ (B.unit i).mem,smul_kronecker]

end Seeds

end Chamber

end Torus
end Kpz.Yangian.RootConstruction

