import Kpz.Yangian.Alternating

/-!
# A highest vector in the alternating square

Lower a highest vector by a simple root. Its only possible raising
is back to the highest line, so its alternating product with the
highest vector is again highest.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Yangian

variable {N N' d m : ℕ} {G : LieAlg N} {G' : LieAlg N'}
    {V : Rep G (Fin d)} {W : Rep G' (Fin m)} {I J : Type*} [Fintype I] [Fintype J]
    {R : RootBasis V I J} {A : RootBasis W I J}
    {v : One d} {x y : One m} {ν η : I → ℝ}

namespace RootBasis

lemma additive_values (R : RootBasis V I J) (u : I → ℝ) : R.Weight (R.values u) := by
  intro i j k hij
  simp only [values,fun a => R.additive a i j k hij,mul_add,Finset.sum_add_distrib]

lemma HasWeight.highest (hx : A.HasWeight x ν) (he : ∀ i, A.E i * x = 0) : A.Highest x where
  annihilated := he
  eigen a := Submodule.mem_span_singleton.mpr ⟨_,(hx a).symm⟩

lemma Highest.simple_lower (hx : A.Highest x) (hW : W.cT ≠ 0)
    {g : J → ℝ} (hg : A.Weight g) (hp : ∀ i, 1 ≤ g i) {δ : J} (hδ : g δ = 1)
    (i : J) : A.E i * (A.F δ * x) ∈ ℂ ∙ x := by
  by_cases he : i = δ
  · subst i
    exact hx.diagonal hW δ
  have hz (k : J) : A.N i k δ = 0 := by
    by_contra h
    linarith [hp i,hp k,hg i k δ h]
  rw [hx.offDiagonal he]
  simp only [hz,Complex.ofReal_zero,zero_smul,Finset.sum_const_zero,neg_zero]
  exact Submodule.zero_mem _

end RootBasis

namespace Alternating

variable (D : Alternating R v A x y)

theorem highest (hinj : Function.Injective D.L)
    (hra : ∀ i M, D.L (R.E i * M) = total (A.E i) * D.L M)
    (hct : ∀ a M, D.L (R.H a * M) = total (A.H a) * D.L M)
    (hx : A.HasWeight x ν) (hy : A.HasWeight y η)
    (he : ∀ i, A.E i * x = 0) (hr : ∀ i, A.E i * y ∈ ℂ ∙ x) :
    R.Highest v := by
  constructor
  · intro i
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hr i)
    apply hinj
    rw [hra,D.image,mul_sub,total_kron,total_kron,he,← hc,zero_kronecker,
      kronecker_zero,zero_add,add_zero,kronecker_smul,smul_kronecker,sub_self,map_zero]
  · intro a
    apply Submodule.mem_span_singleton.mpr
    refine ⟨(ν a : ℂ) + η a,hinj ?_⟩
    rw [map_smul,hct,D.image,mul_sub,total_kron,total_kron,hx a,hy a,
      smul_kronecker,smul_kronecker,kronecker_smul,kronecker_smul,
      smul_sub,add_smul,add_smul]
    abel

end Alternating

end Kpz.Yangian
