import Kpz.ThermalCurrent.VertexRootCover

/-!
# Detection by a monomial of prescribed weight

For a highest vector of the Levi action, the restriction to diagonal
monomials is injective. Every nonzero value specifies each exponent
through the Cartan weight, and the long-root string bounds the exponent
by the power of the auxiliary representation.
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


namespace Cover

variable {dual : Bool} (q : Cover R.rootWeight ω Γ dual)

def diagOp (i : I) := R.F (q.index i)

lemma length (i : I) : R.rootWeight (q.index i) ⬝ᵥ R.rootWeight (q.index i) = 2 := by
  rw [q.root,Γ.norm]

lemma commute_diag
    (hc : ∀ j, ω ⬝ᵥ R.rootWeight j = 0 ∨ ω ⬝ᵥ R.rootWeight j = 1)
    (i j : I) : Commute (q.diagOp i) (q.diagOp j) :=
  commute hc (q.grade i) (q.grade j)

variable [Nonempty J] {q}

theorem detect (q : Cover R.rootWeight ω Γ dual) (h : RootFrame R ρ)
    (hc : ∀ j, ω ⬝ᵥ R.rootWeight j = 0 ∨ ω ⬝ᵥ R.rootWeight j = 1)
    (hx : R.HighestColumn ((s:ℝ) • ω) X)
    (hy : ∀ δ, ω ⬝ᵥ R.rootWeight δ = 0 → Y * directionOp R dual δ = 0)
    (hz : ∀ w, Y * (monomial q.diagOp w * X) = 0) : Y = 0 := by
  classical
  apply row_ext h.positive.ne' hc hx
  refine restriction (q.commute_diag hc) (fun k i => commute hc k.2 (q.grade i)) ?_ hz
  intro k
  obtain ⟨i,he | ⟨δ,hδ,hstep⟩⟩ := q.step k.1 k.2
  · exact ⟨i,Or.inl (congrArg R.F he)⟩
  have hne : k.1 ≠ q.index i := by
    intro he
    obtain ⟨b,hb⟩ := R.nonzero δ
    have hh := shift_diff hstep
    rw [he,sub_self] at hh
    cases dual <;> simp only [Bool.false_eq_true,ite_false,ite_true,eq_neg_iff_add_eq_zero,
      zero_add] at hh
    · exact hb (congrFun hh.symm b)
    exact hb (congrFun hh b)
  have hd : directionOp R dual δ * X = 0 := by
    cases dual
    · exact levi_kill h.positive.ne' hx hδ
    exact hx.raised δ
  refine ⟨i,Or.inr ⟨directionOp R dual δ,_,active h hstep (q.length i),
    pairing_ad hd (hy δ hδ),?_,?_,?_⟩⟩
  · intro t
    rw [lowering,action hδ t.2 hc]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases h₀ : coefficient R dual δ t.1 j = 0
    · rw [h₀,zero_smul]
      exact Submodule.zero_mem _
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨j,shift_grade hδ t.2 (shift_of_coeff h₀)⟩,rfl⟩)
  · rw [diagOp,action hδ (q.grade i) hc,Finset.sum_eq_single k.1]
    · rfl
    · intro j _ hj
      have h₀ : coefficient R dual δ (q.index i) j = 0 := by
        by_contra hn
        exact hj (h.distinct (sub_left_inj.mp
          ((shift_diff (shift_of_coeff hn)).trans (shift_diff hstep).symm)))
      rw [h₀,zero_smul]
    simp
  intro j hj
  apply other_zero h hc hδ (q.grade i) (q.grade j) hstep hne (q.length i)
  rw [q.root,q.root,Γ.orth j i hj]

lemma bound [DecidableEq I] (h : RootFrame R ρ)
    (hc : ∀ j, ω ⬝ᵥ R.rootWeight j = 0 ∨ ω ⬝ᵥ R.rootWeight j = 1)
    (hx : R.HighestColumn ((s:ℝ) • ω) X)
    {w : List I} (hne : Y * (monomial q.diagOp w * X) ≠ 0) (i : I) :
    w.count i ≤ s := by
  have fact (v : List I) : ∃ P, Commute (q.diagOp i) P ∧
      monomial q.diagOp v = P * q.diagOp i ^ v.count i := by
    induction v with
    | nil => exact ⟨1,Commute.one_right _,by simp [monomial]⟩
    | cons j v ih =>
      obtain ⟨P,hp,he⟩ := ih
      by_cases hij : j = i
      · subst j
        exact ⟨P,hp,by rw [cons,he,← mul_assoc,hp.eq,mul_assoc,
          List.count_cons_self,pow_succ']⟩
      exact ⟨q.diagOp j * P,(q.commute_diag hc i j).mul_right hp,by
        rw [cons,he,List.count_cons_of_ne hij,mul_assoc]⟩
  obtain ⟨P,_,he⟩ := fact w
  by_contra! ht
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show s + 1 ≤ w.count i by omega)
  have hm : q.diagOp i ^ (s+1) * X = 0 := cutoff h hx (q.grade i) (q.length i)
  apply hne
  rw [he,hk,add_comm (s+1),pow_add,Matrix.mul_assoc,Matrix.mul_assoc,hm,
    Matrix.mul_zero,Matrix.mul_zero,Matrix.mul_zero]

omit [Nonempty J] in
lemma weight_sum [DecidableEq I] [Fintype I] (Γ : LongRoots I L) (i : I) (w : List I) :
    Γ.lower (fun j => (i::w).count j) = Γ.γ i + Γ.lower (fun j => w.count j) := by
  have he (j : I) : ((((i::w).count j):ℝ) • Γ.γ j) =
      (if j = i then Γ.γ i else 0) + (w.count j:ℝ) • Γ.γ j := by
    by_cases h : j = i
    · subst j
      rw [List.count_cons_self,Nat.cast_succ,add_smul,one_smul,ite_eq_left rfl,add_comm]
    rw [List.count_cons_of_ne (Ne.symm h),ite_eq_right h,zero_add]
  simp only [LongRoots.lower,he,Finset.sum_add_distrib,Finset.sum_ite_eq',mem_univ,ite_true]

omit [Nonempty J] in
lemma frequency [DecidableEq I] [Fintype I] (q : Cover R.rootWeight ω Γ dual)
    (b : L) (w : List I) :
    adM (R.H b) (monomial q.diagOp w) =
      -((Γ.lower (fun i => w.count i) b):ℂ) • monomial q.diagOp w := by
  induction w with
  | nil => simp [LongRoots.lower,monomial,ad_apply]
  | cons i w ih =>
    have he : R.w b (q.index i) = Γ.γ i b := congrFun (q.root i) b
    rw [cons,ad_mul,ih,show adM (R.H b) (q.diagOp i) =
      -(R.w b (q.index i):ℂ) • q.diagOp i from R.eig_lower _ _,he,
      smul_mul_assoc,mul_smul_comm,← add_smul,weight_sum,Pi.add_apply,Complex.ofReal_add,
      neg_add]

omit [Nonempty J] in
lemma weight [DecidableEq I] [Fintype I] (hx : R.HighestColumn ((s:ℝ) • ω) X)
    (hy : ∀ b, Y * R.H b = (η b:ℂ) • Y)
    {w : List I} (hne : Y * (monomial q.diagOp w * X) ≠ 0) :
    η = (s:ℝ) • ω - Γ.lower (fun i => w.count i) := by
  funext b
  have he := q.frequency b w
  rw [ad_apply,sub_eq_iff_eq_add] at he
  have ht := congrArg (fun A => Y * (A * X)) he
  rw [Matrix.mul_assoc,← Matrix.mul_assoc Y,hy,Matrix.smul_mul,Matrix.add_mul,
    Matrix.smul_mul,Matrix.mul_assoc,hx.cartan,Matrix.mul_smul,Matrix.mul_add,
    Matrix.mul_smul,Matrix.mul_smul,← add_smul] at ht
  apply Complex.ofReal_injective
  rw [Pi.sub_apply,Complex.ofReal_sub,sub_eq_neg_add]
  exact smul_left_injective ℂ hne ht

theorem label [Fintype I] (q : Cover R.rootWeight ω Γ dual) (h : RootFrame R ρ)
    (hc : ∀ j, ω ⬝ᵥ R.rootWeight j = 0 ∨ ω ⬝ᵥ R.rootWeight j = 1)
    (hx : R.HighestColumn ((s:ℝ) • ω) X)
    (hy : ∀ δ, ω ⬝ᵥ R.rootWeight δ = 0 → Y * directionOp R dual δ = 0)
    (hw : ∀ b, Y * R.H b = (η b:ℂ) • Y) (hn : Y ≠ 0) :
    ∃ u : I → ℕ, (∀ i, u i ≤ s) ∧ η = (s:ℝ) • ω - Γ.lower (fun i => u i) := by
  classical
  obtain ⟨w,hne⟩ := not_forall.mp (mt (q.detect h hc hx hy) hn)
  exact ⟨fun i => w.count i,bound h hc hx hne,weight hx hw hne⟩

theorem one_column [Fintype I] (q : Cover R.rootWeight ω Γ dual) (h : RootFrame R ρ)
    (hc : ∀ j, ω ⬝ᵥ R.rootWeight j = 0 ∨ ω ⬝ᵥ R.rootWeight j = 1)
    (hx : R.HighestColumn ((s:ℝ) • ω) X) (η : L → ℝ) :
    ∃ Z : Matrix (Fin d) Unit ℂ, ∀ Y : Matrix Unit (Fin d) ℂ,
      (∀ δ, ω ⬝ᵥ R.rootWeight δ = 0 → Y * directionOp R dual δ = 0) →
      (∀ b, Y * R.H b = (η b:ℂ) • Y) → Y * Z = 0 → Y = 0 := by
  classical
  by_cases hv : ∃ v : List I, η = (s:ℝ) • ω - Γ.lower (fun i => v.count i)
  · obtain ⟨v,hv⟩ := hv
    refine ⟨monomial q.diagOp v * X,fun Y hy hw hz => q.detect h hc hx hy (fun w => ?_)⟩
    by_contra hn
    have he := sub_right_inj.mp (hv.symm.trans (weight hx hw hn))
    have hp : v.Perm w := by
      refine List.perm_iff_count.mpr fun i => ?_
      have hh := congrArg (fun u => Γ.γ i ⬝ᵥ u) he
      rw [Γ.lower_pair,Γ.lower_pair] at hh
      exact_mod_cast (mul_right_cancel₀ (by norm_num : (2:ℝ) ≠ 0) hh)
    exact hn (by rw [← perm hp (q.commute_diag hc),hz])
  exact ⟨0,fun _ hy hw _ => q.detect h hc hx hy (fun w => by
    by_contra hn
    exact hv ⟨w,weight hx hw hn⟩)⟩

end Cover
end Branching
end Kpz.ThermalCurrent
