import Kpz.ThermalCurrent.VertexRootHalf

/-!
# A root string starting at a long root

Suppose the first step by a fixed Levi root is nonzero. If the
starting root is long, the opposite first step cannot exist.
Commuting a lowering operator through the successive raising
operators then gives the length of the string. Its last root has
the same squared length as the starting root.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


namespace Branching

open Kpz.ThermalRegister.Casimir

variable {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J L : Type} [Fintype L] [Fintype J] {R : RootBasis V L J}
    {ρ ω η : L → ℝ} {Γ : LongRoots I L} {a : I → J}
    {X : Matrix (Fin d) Unit ℂ} {Y : Matrix Unit (Fin d) ℂ}


variable {A M : One d} {μ ν : L → ℝ} {i : J}

lemma ad_weight (ha : R.AdjointWeight A μ) (hm : R.AdjointWeight M ν) :
    R.AdjointWeight (adM A M) (μ+ν) := by
  intro b
  rw [grade_bracket (ha b) (hm b),Pi.add_apply,Complex.ofReal_add]

lemma adjoint_weight (ha : R.AdjointWeight A μ) : R.AdjointWeight Aᴴ (-μ) := by
  intro b
  have he := congrArg Matrix.conjTranspose (ha b)
  rw [ad_apply,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    R.herm,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal] at he
  rw [Pi.neg_apply,Complex.ofReal_neg,neg_smul,← he,neg_sub,ad_apply]

lemma grade_one (hV : V.cT ≠ 0)
    (hc : ∀ j, ω ⬝ᵥ R.rootWeight j = 0 ∨ ω ⬝ᵥ R.rootWeight j = 1)
    (hm : M ∈ lieImage V) (hn : M ≠ 0) (hw : R.AdjointWeight M ν)
    (hg : ω ⬝ᵥ ν = 1) : ∃ j, R.rootWeight j = ν := by
  rcases hw.mem hV hm hn with he | ⟨j,he⟩ | ⟨j,he⟩
  · rw [he,dotProduct_zero] at hg
    exact (zero_ne_one hg).elim
  · exact ⟨j,he.symm⟩
  rw [he,dotProduct_neg] at hg
  rcases hc j with h | h <;> linarith

lemma linear_weight (hm : R.AdjointWeight M ν) (u : L → ℝ) :
    adM (R.linearH u) M = ((u ⬝ᵥ ν:ℝ):ℂ) • M := by
  unfold RootBasis.AdjointWeight at hm
  simp only [RootBasis.linearH,ad_sum_left,ad_smul_left,hm,smul_smul,← Finset.sum_smul,
    dotProduct,Complex.ofReal_sum,Complex.ofReal_mul]

def chain (A M : One d) (k : ℕ) := (adM A)^[k] M

lemma chain_zero (A M : One d) : chain A M 0 = M := rfl

lemma chain_step (A M : One d) (k : ℕ) : chain A M (k+1) = adM A (chain A M k) := by
  rw [chain,Function.iterate_succ_apply']
  rfl

lemma chain_mem (ha : A ∈ lieImage V) (hm : M ∈ lieImage V) (k : ℕ) :
    chain A M k ∈ lieImage V := by
  induction k with
  | zero => exact hm
  | succ k ih => rw [chain_step]; exact lieImage_ad ha ih

lemma chain_weight (ha : R.AdjointWeight A μ) (hm : R.AdjointWeight M ν) (k : ℕ) :
    R.AdjointWeight (chain A M k) (ν + (k:ℝ) • μ) := by
  induction k with
  | zero => simpa only [chain_zero,Nat.cast_zero,zero_smul,add_zero] using hm
  | succ k ih =>
    rw [chain_step,Nat.cast_succ,add_smul,one_smul,← add_assoc,add_comm]
    exact ad_weight ha ih

lemma chain_last (hV : V.cT ≠ 0) (ha : A ∈ lieImage V) (hm : M ∈ lieImage V)
    (ha' : R.AdjointWeight A μ) (hm' : R.AdjointWeight M ν)
    (hn : μ ≠ 0) (he : adM A M ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ chain A M k ≠ 0 ∧ chain A M (k+1) = 0 := by
  let S := {k | chain A M k ≠ 0}
  let f := fun k : ℕ => ν + (k:ℝ) • μ
  have hf : Function.Injective f := by
    intro i j hij
    exact_mod_cast smul_left_injective ℝ hn (add_left_cancel hij)
  have hs : S.Finite := by
    apply Set.Finite.of_finite_image _ hf.injOn
    apply R.finite_rootOrZero.subset
    rintro _ ⟨k,hk,rfl⟩
    exact (chain_weight ha' hm' k).mem hV (chain_mem ha hm k) hk
  have hh : 1 ∈ S := he
  obtain ⟨k,hk,hle⟩ := Set.exists_max_image S id hs ⟨1,hh⟩
  refine ⟨k,hle 1 hh,hk,?_⟩
  by_contra h
  exact (Nat.lt_succ_self k).not_ge (hle _ h)

lemma chain_lower (ha : R.AdjointWeight A μ) (hm : R.AdjointWeight M ν)
    (hb : adM A Aᴴ = R.linearH μ) (hz : adM Aᴴ M = 0) (k : ℕ) :
    adM Aᴴ (chain A M (k+1)) =
      (-(((k:ℝ)+1)*(μ ⬝ᵥ ν + (k:ℝ)/2*(μ ⬝ᵥ μ)):ℝ):ℂ) • chain A M k := by
  have he : adM Aᴴ A = -R.linearH μ := by rw [ad_skew,hb]
  have ht (k : ℕ) :
      adM Aᴴ (chain A M (k+1)) =
      -((μ ⬝ᵥ (ν + (k:ℝ) • μ):ℝ):ℂ) • chain A M k +
        adM A (adM Aᴴ (chain A M k)) := by
    rw [chain_step,ad_derivation,he,ad_apply (-(R.linearH μ)),neg_mul,mul_neg,
      neg_sub_neg,← neg_sub,← ad_apply,linear_weight (chain_weight ha hm k),neg_smul]
  induction k with
  | zero => simp only [ht 0,chain_zero,hz,map_zero,add_zero,Nat.cast_zero,zero_smul,
      zero_div,zero_mul,zero_add,one_mul]
  | succ k ih =>
    rw [ht (k+1),ih,map_smul,← chain_step,← add_smul,dotProduct_add,dotProduct_smul,
      smul_eq_mul]
    congr 1
    push_cast
    ring

theorem reflect_long [Nonempty J] (h : RootFrame R ρ)
    (hc : ∀ j, ω ⬝ᵥ R.rootWeight j = 0 ∨ ω ⬝ᵥ R.rootWeight j = 1)
    (hi : ω ⬝ᵥ R.rootWeight i = 1) (hn : R.rootWeight i ⬝ᵥ R.rootWeight i = 2)
    (ha : A ∈ lieImage V) (ha' : R.AdjointWeight A μ)
    (hb : adM A Aᴴ = R.linearH μ) (hg : ω ⬝ᵥ μ = 0) (hp : 0 < μ ⬝ᵥ μ)
    (he : adM A (R.E i) ≠ 0) :
    ∃ (k : ℕ) (j : J), 0 < k ∧ R.rootWeight j = R.rootWeight i + (k:ℝ) • μ ∧
      R.rootWeight j ⬝ᵥ R.rootWeight j = 2 := by
  have hi' := R.adjoint_raise i
  have hz : adM Aᴴ (R.E i) = 0 := by
    by_contra hh
    obtain ⟨j,hj⟩ := grade_one h.positive.ne' hc (lieImage_ad ha (R.root i)) he
      (ad_weight ha' hi') (by rw [dotProduct_add,hg,hi,zero_add])
    obtain ⟨k,hk⟩ := grade_one h.positive.ne' hc
      (lieImage_ad (lieImage_star ha) (R.root i)) hh (ad_weight (adjoint_weight ha') hi')
      (by rw [dotProduct_add,dotProduct_neg,hg,hi,neg_zero,zero_add])
    have hj' := h.short j
    have hk' := h.short k
    rw [hj,add_dotProduct,dotProduct_add,dotProduct_add] at hj'
    rw [hk,add_dotProduct,dotProduct_add,dotProduct_add,neg_dotProduct,neg_dotProduct,
      dotProduct_neg,dotProduct_neg] at hk'
    linarith
  have hm : μ ≠ 0 := by
    rintro rfl
    rw [zero_dotProduct] at hp
    exact hp.false
  obtain ⟨k,hk,hk',hl⟩ := chain_last h.positive.ne' ha (R.root i) ha' hi' hm he
  obtain ⟨j,hj⟩ := grade_one h.positive.ne' hc (chain_mem ha (R.root i) k) hk'
    (chain_weight ha' hi' k) (by rw [dotProduct_add,dotProduct_smul,hg,smul_zero,hi,add_zero])
  refine ⟨k,j,hk,hj,?_⟩
  have ht := chain_lower ha' hi' hb hz k
  rw [hl,map_zero] at ht
  have ht' := Complex.ofReal_eq_zero.mp ((smul_eq_zero.mp ht.symm).resolve_right hk')
  have hzero := (mul_eq_zero.mp (neg_eq_zero.mp ht')).resolve_left (by positivity)
  rw [hj,add_dotProduct,dotProduct_add,dotProduct_add,smul_dotProduct,dotProduct_smul,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    dotProduct_comm (R.rootWeight i) μ,hn]
  nlinarith [congrArg (fun x => 2*(k:ℝ)*x) hzero]

end Branching
end Kpz.ThermalCurrent
