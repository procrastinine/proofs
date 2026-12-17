import Kpz.Yangian.LoweringSpan

/-!
# Counting ordered lowering monomials

Permuting a word of lowering operators changes it by a combination
of shorter words. If the Kth power of every lowering operator
vanishes, at most K choices of exponent per positive root are
needed to span the representation.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace PowerWords

variable {I J : Type} [Fintype I] [Fintype J] {K : ℕ}
    {R : RootBasis V I J} {x : Matrix (Fin d) Unit ℂ} {ν : I → ℝ}

def word (R : RootBasis V I J) (w : List J) := (w.map R.F).prod

lemma word_cons (R : RootBasis V I J) (j : J) (w : List J) :
    word R (j::w) = R.F j * word R w := rfl

lemma word_append (R : RootBasis V I J) (u v : List J) :
    word R (u++v) = word R u * word R v := by
  rw [word,List.map_append,List.prod_append]
  rfl

variable {M : Submodule ℂ (Matrix (Fin d) Unit ℂ)}

theorem permuted (h : ∀ w : List J, w.length < n → word R w * x ∈ M)
    {v w : List J} (e : v.Perm w)
    (p : List J) (hl : p.length + v.length ≤ n) :
    word R (p++v)*x - word R (p++w)*x ∈ M := by
  induction e generalizing p with
  | nil => rw [sub_self]; exact M.zero_mem
  | cons a e ih =>
    have hx := ih (p++[a]) (by simp only [List.length_append,List.length_singleton]; simp at hl; omega)
    simpa only [List.append_assoc,List.singleton_append] using hx
  | swap a b l =>
    have he : word R (p++b::a::l)*x - word R (p++a::b::l)*x =
        word R p * (adM (R.F b) (R.F a) * (word R l * x)) := by
      rw [word_append,word_append,ad_apply,Matrix.sub_mul,Matrix.mul_sub]
      simp only [word_cons,Matrix.mul_assoc]
    rw [he,R.toRootBrackets.lower,Matrix.neg_mul,Matrix.mul_neg,Matrix.sum_mul,
      Matrix.mul_sum]
    refine M.neg_mem (M.sum_mem fun k _ => ?_)
    rw [Matrix.smul_mul,Matrix.mul_smul]
    apply M.smul_mem
    have hx := h (p++k::l) (by simp only [List.length_cons,List.length_append] at hl ⊢; omega)
    simpa only [word_append,word_cons,Matrix.mul_assoc] using hx
  | trans e e' ih ih' =>
    have ht := M.add_mem (ih p hl) (ih' p (by rw [← e.length_eq]; exact hl))
    rwa [sub_add_sub_cancel] at ht

omit [Fintype J] in
private lemma gather [DecidableEq J] (j : J) (w : List J) (h : K ≤ w.count j) :
    ∃ t : List J, w.Perm (List.replicate K j ++ t) := by
  induction K generalizing w with
  | zero => exact ⟨w,by simp⟩
  | succ k ih =>
    have hj : j ∈ w := List.count_pos_iff.mp (by omega)
    obtain ⟨t,ht⟩ := ih (w.erase j) (by rw [List.count_erase_self]; omega)
    exact ⟨t,by rw [List.replicate_succ,List.cons_append]
                exact (List.perm_cons_erase hj).trans (ht.cons j)⟩

omit [Fintype J] in
private lemma representatives [DecidableEq J] (K : ℕ) :
    ∃ w : (J → Fin K) → List J, ∀ v : List J, (∀ j, v.count j < K) →
      ∃ i, v.Perm (w i) := by
  have h (i : J → Fin K) : ∃ w : List J,
      (∃ v : List J, ∀ j, v.count j = (i j).val) → ∀ j, w.count j = (i j).val := by
    by_cases he : ∃ v : List J, ∀ j, v.count j = (i j).val
    · obtain ⟨v,hv⟩ := he
      exact ⟨v,fun _ => hv⟩
    exact ⟨[],fun a => (he a).elim⟩
  choose w hw using h
  refine ⟨w,fun v hv => ?_⟩
  let i := fun j => (⟨v.count j,hv j⟩ : Fin K)
  exact ⟨i,List.perm_iff_count.mpr (fun j => (hw i ⟨v,fun _ => rfl⟩ j).symm)⟩

theorem bounded_span [DecidableEq J] (hn : ∀ j, R.F j ^ K = 0)
    (x : Matrix (Fin d) Unit ℂ) :
    ∃ u : (J → Fin K) → Matrix (Fin d) Unit ℂ,
      ∀ v : List J, word R v * x ∈ Submodule.span ℂ (Set.range u) := by
  obtain ⟨w,hw⟩ := representatives (J:=J) K
  let u := fun i => word R (w i) * x
  let M := Submodule.span ℂ (Set.range u)
  refine ⟨u,?_⟩
  suffices h : ∀ n : ℕ, ∀ v : List J, v.length < n → word R v * x ∈ M from
    fun v => h (v.length+1) v (by omega)
  intro n
  induction n with
  | zero => intro v hv; omega
  | succ n ih =>
    intro v hv
    have step {z : List J} (he : v.Perm z) (hz : word R z * x ∈ M) :
        word R v * x ∈ M := by
      have hp := permuted ih he [] (by simp; omega)
      rw [List.nil_append,List.nil_append] at hp
      simpa only [sub_add_cancel] using M.add_mem hp hz
    by_cases h : ∀ j, v.count j < K
    · obtain ⟨i,hi⟩ := hw v h
      exact step hi (Submodule.subset_span ⟨i,rfl⟩)
    push Not at h
    obtain ⟨j,hj⟩ := h
    obtain ⟨t,ht⟩ := gather j v hj
    refine step ht ?_
    rw [word_append,word,List.map_replicate,List.prod_replicate,hn,
      Matrix.zero_mul,Matrix.zero_mul]
    exact M.zero_mem


lemma columns {Q : One d} (h : R.Lowered x Q)
    (hx : ∀ w : List J, word R w * x ∈ M)
    (c : Matrix (Fin d) Unit ℂ) (w : List J) :
    word R w * (Q * c) ∈ M := by
  induction h generalizing w with
  | start b =>
    have he : b * c = (b * c) () () • (1 : Matrix Unit Unit ℂ) := by
      ext i j
      cases i
      cases j
      simp
    rw [Matrix.mul_assoc x,he,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul]
    exact M.smul_mem _ (hx w)
  | zero => rw [Matrix.zero_mul,Matrix.mul_zero]; exact M.zero_mem
  | add _ _ hi hj =>
    rw [Matrix.add_mul,Matrix.mul_add]
    exact M.add_mem (hi w) (hj w)
  | smul z _ hi =>
    rw [Matrix.smul_mul,Matrix.mul_smul]
    exact M.smul_mem z (hi w)
  | lower j _ hi =>
    have he : word R [j] = R.F j := by simp [word]
    simpa only [word_append,he,Matrix.mul_assoc] using hi (w++[j])

theorem dim_le (hx : R.HighestColumn ν x) (hV : V.cT ≠ 0)
    (hn : ∀ j, R.F j ^ K = 0) : d ≤ K ^ Fintype.card J := by
  classical
  obtain ⟨u,hu⟩ := bounded_span hn x
  have ht : Submodule.span ℂ (Set.range u) = ⊤ := by
    refine top_unique ?_
    intro c _
    simpa only [Matrix.one_mul,show word R [] = 1 from rfl] using
      columns (RootBasis.Lowered.all hx hV 1) hu c []
  have hd := finrank_le_of_span_eq_top ht
  simpa [Module.finrank_matrix,Fintype.card_fun] using hd

end PowerWords
end Kpz.ThermalCurrent
