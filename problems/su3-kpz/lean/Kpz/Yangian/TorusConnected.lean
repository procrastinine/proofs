import Kpz.Yangian.TorusIdeal

/-!
# Connectivity from simplicity

If the simple directions split into two orthogonal parts, a
nonzero positive bracket cannot join their supports. Induction
would force every positive root to lie entirely on one side.
The highest root has full support, ruling out the split.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.RootConstruction

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

namespace Torus

variable {C : Torus V r} {w v : Fin r → ℝ} {X Y : One d}
namespace Chamber
variable {D : C.Chamber} {i j : D.Positive}

lemma bracket_support (hx : C.Eigen i.val X) (hy : C.Eigen j.val Y)
    (hn : adM X Y ≠ 0) (ho : i.val ⬝ᵥ j.val = 0) :
    ∃ a, 0 < coeff i a ∧ 0 < coeff j a := by
  obtain ⟨A,ha⟩ := normalized i
  obtain ⟨B,hb⟩ := normalized j
  have he := from_bracket ha hb (D.nonzero i) (D.nonzero j) hx hy hn D.cpos.ne'
  have hf : adM Aᴴ B ≠ 0 := by
    intro hz
    have ht := ha.norm_diff D.cpos.ne' hb.toEigen
    rw [hz,mul_zero,ntr_eq_zero_of_trace _ (trace_zero _ _),Complex.zero_re,ho,
      zero_mul,add_zero] at ht
    exact he (eq_zero_of_re_ntr_conjTranspose_mul_self _ ht.symm.le)
  have hd : -i.val + j.val ≠ 0 := by
    intro e
    rw [← neg_add_eq_zero.mp e] at ho
    exact D.nonzero i (dotProduct_self_eq_zero.mp ho)
  rcases D.signs (direction_difference (i:=i) (j:=j) ha.toEigen hb.toEigen hf) hd with
    ⟨k,hk⟩|⟨k,hk⟩
  · have hm := coeff_add (i:=j) (j:=i) (k:=k) (by rw [← hk,add_neg_cancel_left])
    obtain ⟨a,hp⟩ := exists_coeff i
    exact ⟨a,hp,by rw [hm]; exact hp.trans_le (Nat.le_add_right _ _)⟩
  have hm := coeff_add (i:=i) (j:=j) (k:=k) (by
    have hk' := congrArg Neg.neg hk
    rw [neg_neg] at hk'
    rw [← hk']
    abel)
  obtain ⟨a,hp⟩ := exists_coeff j
  exact ⟨a,by rw [hm]; exact hp.trans_le (Nat.le_add_right _ _),hp⟩

def Inside (s : Set D.Node) (i : D.Positive) := ∀ a, 0 < coeff i a → a ∈ s

lemma Inside.plus {k : D.Positive} {s : Set D.Node} (hi : Inside s i) (hj : Inside s j)
    (he : k.val = i.val + j.val) : Inside s k := by
  intro a ha
  rw [coeff_add he,Pi.add_apply] at ha
  by_cases hz : coeff i a = 0
  · rw [hz,zero_add] at ha
    exact hj _ ha
  exact hi _ (Nat.pos_of_ne_zero hz)

lemma Inside.no_cross {s : Set D.Node} (hi : Inside s i) (hj : Inside sᶜ j)
    (ho : ∀ a ∈ s, ∀ b ∉ s, root a ⬝ᵥ root b = 0)
    (hx : C.Eigen i.val X) (hy : C.Eigen j.val Y) (hn : adM X Y ≠ 0) : False := by
  have hs : i.val ⬝ᵥ j.val = 0 := by
    rw [pairing]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases ha : coeff i a = 0
    · rw [ha,Nat.cast_zero,zero_mul,zero_mul]
    by_cases hb : coeff j b = 0
    · rw [hb,Nat.cast_zero,mul_zero,zero_mul]
    rw [ho a (hi a (Nat.pos_of_ne_zero ha)) b (hj b (Nat.pos_of_ne_zero hb)),mul_zero]
  obtain ⟨a,ha,hb⟩ := bracket_support hx hy hn hs
  exact hj a hb (hi a ha)

lemma sides (s : Set D.Node) (ho : ∀ a ∈ s, ∀ b ∉ s, root a ⬝ᵥ root b = 0) :
    ∀ i : D.Positive, Inside s i ∨ Inside sᶜ i := by
  classical
  refine Chamber.induction _ ?_ ?_
  · intro i hi
    let a : D.Node := ⟨i,hi⟩
    have hm : ∀ t : Set D.Node, a ∈ t → Inside t i := by
      intro t ht b hb
      by_cases he : b = a
      · exact he.symm ▸ ht
      change 0 < coeff a.val b at hb
      rw [coeff_other b a he] at hb
      exact (lt_irrefl _ hb).elim
    by_cases h : a ∈ s
    · exact Or.inl (hm s h)
    exact Or.inr (hm sᶜ h)
  rintro i j k he X Y hx hy hn (hj|hj) (hk|hk)
  · exact Or.inl (hj.plus hk he.symm)
  · exact (hj.no_cross hk ho hx hy hn).elim
  · exact (hk.no_cross hj ho hy hx (by rw [ad_skew]; exact neg_ne_zero.mpr hn)).elim
  exact Or.inr (hj.plus hk he.symm)

lemma Seeds.Highest.connected {B : Seeds D} {θ : D.Positive} (h : B.Highest θ)
    (s : Finset D.Node) (hs : s.Nonempty) (ht : s ≠ Finset.univ) :
    ∃ i ∈ s, ∃ j ∉ s, root i ⬝ᵥ root j < 0 := by
  by_contra! he
  have ho : ∀ a ∈ (s : Set D.Node), ∀ b ∉ (s : Set D.Node), root a ⬝ᵥ root b = 0 := by
    intro a ha b hb
    have hd : a.val ≠ b.val := fun e => hb (Subtype.ext e ▸ ha)
    exact le_antisymm (a.prop.obtuse b.prop hd) (he a ha b hb)
  rcases sides s ho θ with h₁|h₁
  · exact ht (Finset.eq_univ_iff_forall.mpr fun i => h₁ i (h.full_support i))
  obtain ⟨a,ha⟩ := hs
  exact h₁ a (h.full_support a) ha

end Chamber

end Torus
end Kpz.Yangian.RootConstruction

