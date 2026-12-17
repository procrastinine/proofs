import Kpz.Yangian.Triangle
import Kpz.LaxFamily.OneSite
import Kpz.LaxFamily.SectorChain
import Kpz.CurrentBound.Concrete

/-!
# Commutation equations in two independent matrix algebras

A family with scalar commutant determines the traceless part of a matrix
linearly from the family of its commutators. Applied to the blocks of
a matrix on a tensor product, this reconstruction commutes with both
actions on the spectator factor.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Yangian.Mixed

variable {α β γ : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
  {I J : Type}

def ScalarComm (A : I → Mat α) : Prop :=
  ∀ X : Mat α, (∀ i, Commute X (A i)) → ∃ z : ℂ, X = z • 1

def entry (i j : β) : PairM α β →ₗ[ℂ] Mat α where
  toFun M := blkM M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
lemma entry_apply (M : PairM α β) (i j : β) (x y : α) :
    entry i j M x y = M (x,i) (y,j) := rfl

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
lemma ext_entry {X Y : PairM α β} (h : ∀ i j, entry i j X = entry i j Y) : X = Y := by
  ext ⟨a,i⟩ ⟨b,j⟩
  exact congrFun (congrFun (h i j) a) b

lemma entry_aux_mul (A : Mat α) (X : PairM α β) (i j : β) :
    entry i j (auxHom α β A * X) = A * entry i j X :=
  blkM_kron_mul A X i j

lemma entry_mul_aux (A : Mat α) (X : PairM α β) (i j : β) :
    entry i j (X * auxHom α β A) = entry i j X * A :=
  blkM_mul_kron A X i j

lemma entry_ad_aux (A : Mat α) (X : PairM α β) (i j : β) :
    entry i j (adM X (auxHom α β A)) = adM (entry i j X) A := by
  rw [ad_apply,map_sub,entry_mul_aux,entry_aux_mul,ad_apply]

lemma entry_site_mul (B : Mat β) (X : PairM α β) (i j : β) :
    entry i j (siteHom α β B * X) = ∑ k, B i k • entry k j X :=
  blkM_onekron_mul B X i j

lemma entry_mul_site (B : Mat β) (X : PairM α β) (i j : β) :
    entry i j (X * siteHom α β B) = ∑ k, B k j • entry i k X :=
  blkM_mul_onekron B X i j

lemma entry_site (B : Mat β) (i j : β) : entry i j (siteHom α β B) = B i j • 1 := by
  ext a b
  rw [entry_apply,siteHom_apply,kronecker_apply,Matrix.smul_apply,smul_eq_mul,mul_comm]

omit [DecidableEq α] [Fintype β] [DecidableEq β] in
lemma entry_trL (X : PairM α β) (i j : β) : trL X i j = ntr (entry i j X) := rfl

lemma comm_pair (A : Mat α) (B : Mat β) : Commute (auxHom α β A) (siteHom α β B) := by
  rw [auxHom_apply,siteHom_apply,Commute,SemiconjBy,← mul_kronecker_mul,
    ← mul_kronecker_mul,mul_one,one_mul,mul_one,one_mul]

lemma ScalarComm.first [Nonempty α] {A : I → Mat α} (h : ScalarComm A)
    (X : PairM α β) (hc : ∀ i, Commute X (auxHom α β (A i))) :
    X = siteHom α β (trL X) := by
  apply ext_entry
  intro i j
  rw [entry_site,entry_trL]
  obtain ⟨z,hz⟩ := h (entry i j X) fun a => by
    have e := congrArg (entry i j) (hc a).eq
    rw [entry_mul_aux,entry_aux_mul] at e
    exact e
  rw [hz,ntr_smul,ntr_one,mul_one]

lemma ScalarComm.second [Nonempty β] {B : J → Mat β} (h : ScalarComm B)
    (X : PairM α β) (hc : ∀ j, Commute X (siteHom α β (B j))) :
    X = auxHom α β (trR X) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  let Y : Mat β := Matrix.of fun x y => X (a,x) (b,y)
  obtain ⟨z,hz⟩ := h Y (fun s => by
    ext x y
    have e := congrFun (congrFun (hc s).eq (a,x)) (b,y)
    rw [siteHom_apply,mul_onekron_apply,onekron_mul_apply] at e
    exact e)
  rw [auxHom_apply,kronecker_apply]
  change Y i j = ntr Y * (1 : Mat β) i j
  rw [hz,ntr_smul,ntr_one,mul_one]
  rfl

def probe (A : I → Mat α) : Mat α →ₗ[ℂ] ℂ × (I → Mat α) where
  toFun X := (ntr X,fun i => adM X (A i))
  map_add' X Y := by
    apply Prod.ext
    · simp [ntr,trace_add,mul_add]
    · funext i
      change adM (X+Y) (A i) = adM X (A i) + adM Y (A i)
      rw [ad_apply,ad_apply,ad_apply,add_mul,mul_add,add_sub_add_comm]
  map_smul' c X := by
    apply Prod.ext
    · exact ntr_smul c X
    · funext i
      change adM (c • X) (A i) = c • adM X (A i)
      rw [ad_apply,ad_apply,smul_mul_assoc,mul_smul_comm,smul_sub]

theorem ScalarComm.reconstruct [Nonempty α] {A : I → Mat α} (h : ScalarComm A) :
    ∃ L : (I → Mat α) →ₗ[ℂ] Mat α,
      ∀ X, L (fun i => adM X (A i)) = X - ntr X • 1 := by
  obtain ⟨T,hT⟩ := (probe A).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.mpr (by
      intro X hX
      have ht : ntr X = 0 := congrArg Prod.fst hX
      obtain ⟨z,hz⟩ := h X fun i => sub_eq_zero.mp
        (show adM X (A i) = 0 from congrFun (congrArg Prod.snd hX) i)
      rw [hz,ntr_smul,ntr_one,mul_one] at ht
      rw [hz,ht,zero_smul]))
  refine ⟨T.comp (LinearMap.inr _ _ _),fun X => ?_⟩
  have he : probe A (X - ntr X • 1) = (0,fun i => adM X (A i)) := by
    rw [map_sub,map_smul]
    apply Prod.ext
    · change ntr X - ntr X * ntr (1 : Mat α) = 0
      rw [ntr_one,mul_one,sub_self]
    · funext i
      change adM X (A i) - ntr X • adM 1 (A i) = _
      rw [ad_apply 1,one_mul,mul_one,sub_self,smul_zero,sub_zero]
  change T (0,fun i => adM X (A i)) = _
  rw [← he,← LinearMap.comp_apply,hT,LinearMap.id_apply]

end Kpz.Yangian.Mixed
