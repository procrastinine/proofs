import Kpz.Yangian.MixedSlices

/-!
# Separating two variations by a common change of basis

Suppose two families act on separate factors. The linearization of
their mutual commutation relation says that two mixed commutators
are equal. After one simultaneous change of basis, each variation
is its partial trace on the corresponding factor.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Yangian.Mixed

variable {α β γ : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
  {I J : Type}

def blocks (i j : β) : (I → PairM α β) →ₗ[ℂ] (I → Mat α) :=
  LinearMap.pi fun a => (entry i j).comp (LinearMap.proj a)

def lift (L : (I → Mat α) →ₗ[ℂ] Mat α) (C : I → PairM α β) : PairM α β :=
  Matrix.of fun u v => L (blocks u.2 v.2 C) u.1 v.1

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
lemma entry_lift (L : (I → Mat α) →ₗ[ℂ] Mat α) (C : I → PairM α β) (p q : β) :
    entry p q (lift L C) = L (blocks p q C) := rfl

lemma lift_ad (L : (I → Mat α) →ₗ[ℂ] Mat α) (C : I → PairM α β) (B : Mat β) :
    adM (lift L C) (siteHom α β B) = lift L (fun i => adM (C i) (siteHom α β B)) := by
  apply ext_entry
  intro p q
  have he : blocks p q (fun i => adM (C i) (siteHom α β B)) =
      (∑ k, B k q • blocks p k C) - ∑ k, B p k • blocks k q C := by
    funext i
    change entry p q (adM (C i) (siteHom α β B)) = _
    simp only [ad_apply,map_sub,entry_mul_site,entry_site_mul,Pi.sub_apply,
      Finset.sum_apply,Pi.smul_apply]
    rfl
  rw [ad_apply,map_sub,entry_mul_site,entry_site_mul,entry_lift,he,map_sub]
  simp only [entry_lift,map_sum,map_smul]

lemma double_ad (X A B : Mat α) (hc : Commute A B) :
    adM (adM X A) B = adM (adM X B) A := by
  have h := ad_comm hc.eq X
  rw [show adM B X = -adM X B by rw [ad_apply,ad_apply,neg_sub],
      show adM A X = -adM X A by rw [ad_apply,ad_apply,neg_sub],map_neg,map_neg] at h
  simp only [ad_apply,neg_sub] at h ⊢
  exact h.symm

lemma ad_sub_left (X Y Z : Mat α) : adM (X-Y) Z = adM X Z - adM Y Z := by
  simp only [ad_apply,sub_mul,mul_sub]
  abel

lemma ad_aux (X Y : Mat α) : adM (auxHom α β X) (auxHom α β Y) =
    auxHom α β (adM X Y) := by rw [ad_apply,ad_apply,map_sub,map_mul,map_mul]

lemma ad_site (X Y : Mat β) : adM (siteHom α β X) (siteHom α β Y) =
    siteHom α β (adM X Y) := by rw [ad_apply,ad_apply,map_sub,map_mul,map_mul]

lemma trR_ad (X : PairM α β) (A : Mat α) :
    trR (adM X (auxHom α β A)) = adM (trR X) A := by
  rw [ad_apply,auxHom_apply,trR_sub,trR_mul_kron,trR_kron_mul,ad_apply]

lemma trL_ad (X : PairM α β) (B : Mat β) :
    trL (adM X (siteHom α β B)) = adM (trL X) B := by
  rw [ad_apply,siteHom_apply,trL_sub,trL_mul_one_kron,trL_one_kron_mul,ad_apply]

variable [Nonempty α] [Nonempty β] {A : I → Mat α} {B : J → Mat β}

theorem split (ha : ScalarComm A) (hb : ScalarComm B)
    (C : I → PairM α β) (D : J → PairM α β)
    (h : ∀ i j, adM (C i) (siteHom α β (B j)) = adM (D j) (auxHom α β (A i))) :
    ∃ X : PairM α β,
      (∀ i, C i = adM X (auxHom α β (A i)) + auxHom α β (trR (C i))) ∧
      (∀ j, D j = adM X (siteHom α β (B j)) + siteHom α β (trL (D j))) := by
  obtain ⟨L,hL⟩ := ha.reconstruct
  let Y := lift L C
  have hy (j : J) : adM Y (siteHom α β (B j)) = D j - siteHom α β (trL (D j)) := by
    unfold Y
    rw [lift_ad]
    apply ext_entry
    intro p q
    have he : blocks p q (fun i => adM (C i) (siteHom α β (B j))) =
        fun i => adM (entry p q (D j)) (A i) := by
      funext i
      exact (congrArg (entry p q) (h i j)).trans (entry_ad_aux _ _ _ _)
    rw [entry_lift,he,hL,map_sub,entry_site,entry_trL]
  refine ⟨Y - auxHom α β (trR Y),fun i => ?_,fun j => ?_⟩
  · have hc (j : J) : Commute (C i - adM Y (auxHom α β (A i))) (siteHom α β (B j)) := by
      apply sub_eq_zero.mp
      change adM _ _ = 0
      rw [ad_sub_left,h,double_ad _ _ _ (comm_pair _ _),hy,ad_sub_left,
        ad_apply (siteHom _ _ _),(comm_pair _ _).eq,sub_self,sub_zero,sub_self]
    have h' := hb.second _ hc
    rw [trR_sub,trR_ad,map_sub] at h'
    rw [ad_sub_left,ad_aux]
    linear_combination (norm := abel) h'
  · rw [ad_sub_left,hy,ad_apply (auxHom _ _ _),(comm_pair _ _).eq,sub_self,sub_zero,sub_add_cancel]

theorem joint_scalar (ha : ScalarComm A) (hb : ScalarComm B) (X : PairM α β)
    (hx : ∀ i, Commute X (auxHom α β (A i))) (hy : ∀ j, Commute X (siteHom α β (B j))) :
    ∃ z : ℂ, X = z • 1 := by
  have h := ha.first X hx
  rw [hb.second X hy,auxHom_apply,trL_kron,map_smul,map_one] at h
  exact ⟨ntr (trR X), (hb.second X hy).trans h⟩

end Kpz.Yangian.Mixed
