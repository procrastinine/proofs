import Kpz.Yangian.MixedSplit
import Kpz.Profile.LimitEmbedding

/-!
# Two auxiliary factors at a common physical site

The same extension that acts on the auxiliary entries of a scattering
row places two gates on a common site. Taking one partial trace over
the auxiliary pair recovers the remaining gate.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Yangian.Mixed

variable {α β γ : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
  {I J : Type}

open Kpz.Profile.Cut

variable (α β γ)

abbrev left := extend γ (auxHom α β)
abbrev right := extend γ (siteHom α β)
abbrev firstTwo := auxHom (α × β) γ
abbrev lastOnly := siteHom (α × β) γ

variable {α β γ}

lemma entry_extend (f : Mat α →ₐ[ℂ] Mat β) (X : PairM α γ) (i j : γ) :
    entry i j (extend γ f X) = f (entry i j X) := rfl

lemma aux_ad_entry (C : Mat α) (X : PairM α β) (p q : β) :
    entry p q (adM (auxHom α β C) X) = adM C (entry p q X) := by
  rw [ad_apply,map_sub,entry_aux_mul,entry_mul_aux,ad_apply]

lemma left_adj (X : PairM α γ) :
    (left α β γ X)ᴴ = left α β γ Xᴴ :=
  extend_adj _ conjTranspose_auxHom X

lemma right_adj (X : PairM β γ) :
    (right α β γ X)ᴴ = right α β γ Xᴴ :=
  extend_adj _ conjTranspose_siteHom X

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
def action (γ : Type) (F : Mat α →ₗ[ℂ] Mat β) : PairM α γ →ₗ[ℂ] PairM β γ where
  toFun D := Matrix.of fun x y => F (entry x.2 y.2 D) x.1 y.1
  map_add' X Y := by
    ext ⟨x,i⟩ ⟨y,j⟩
    simp only [Matrix.of_apply, map_add, Matrix.add_apply]
  map_smul' z X := by
    ext ⟨x,i⟩ ⟨y,j⟩
    simp only [Matrix.of_apply,map_smul,RingHom.id_apply,Matrix.smul_apply]

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] in
lemma entry_action (F : Mat α →ₗ[ℂ] Mat β) (X : PairM α γ) (i j : γ) :
    entry i j (action γ F X) = F (entry i j X) := rfl

lemma entry_total (D : PairM α γ) (X : Mat α) (S : Mat γ) (p q : γ) :
    entry p q (adM D (auxHom α γ X + siteHom α γ S)) =
      adM (entry p q D) X +
        ((∑ j, S j q • entry p j D) - ∑ i, S p i • entry i q D) := by
  rw [map_add,map_add,entry_ad_aux,ad_apply D (siteHom _ _ _),map_sub,
    entry_mul_site,entry_site_mul]

lemma action_commutes (F : Mat α →ₗ[ℂ] Mat β) (D : PairM α γ)
    {X : Mat α} {Y : Mat β} {S : Mat γ}
    (he : ∀ Z, F (adM Z X) = adM (F Z) Y)
    (hc : Commute D (auxHom α γ X + siteHom α γ S)) :
    Commute (action γ F D) (auxHom β γ Y + siteHom β γ S) := by
  apply sub_eq_zero.mp
  change adM _ _ = 0
  apply ext_entry
  intro p q
  have hh := congrArg F (congrArg (entry p q) (ad_eq_zero hc.eq))
  rw [entry_total] at hh ⊢
  simp only [map_add,map_zero,map_sum,map_sub,map_smul,he,entry_action] at hh ⊢
  exact hh

def pair (T : Mat α) (U : Mat β) : PairM α β := auxHom α β T + siteHom α β U

lemma trR_pair (T : Mat α) (U : Mat β) (Z : PairM α β) :
    trR (adM Z (pair T U)) = adM (trR Z) T := by
  rw [pair,map_add,trR_add,trR_ad,ad_apply Z (siteHom _ _ _),
    trR_sub,siteHom_apply,trR_one_kron_comm,sub_self,add_zero]

lemma trL_pair (T : Mat α) (U : Mat β) (Z : PairM α β) :
    trL (adM Z (pair T U)) = adM (trL Z) U := by
  rw [pair,map_add,trL_add,trL_ad,ad_apply Z (auxHom _ _ _),
    trL_sub,auxHom_apply,trL_kron_one_comm,sub_self,zero_add]

lemma left_pair (T : Mat α) (U : Mat β) (Z : Mat α) :
    adM (auxHom α β Z) (pair T U) = auxHom α β (adM Z T) := by
  rw [pair,map_add,ad_aux,ad_eq_zero (comm_pair Z U).eq,add_zero]

lemma right_pair (T : Mat α) (U : Mat β) (Z : Mat β) :
    adM (siteHom α β Z) (pair T U) = siteHom α β (adM Z U) := by
  rw [pair,map_add,ad_site,ad_eq_zero (comm_pair T Z).symm.eq,zero_add]

lemma left_commutes {T : Mat α} (U : Mat β) {S : Mat γ} {D : PairM α γ}
    (h : Commute D (pair T S)) :
    Commute (left α β γ D) (pair (pair T U) S) :=
  action_commutes (auxHom α β).toLinearMap D (fun Z => (left_pair T U Z).symm) h

lemma right_commutes (T : Mat α) {U : Mat β} {S : Mat γ} {D : PairM β γ}
    (h : Commute D (pair U S)) :
    Commute (right α β γ D) (pair (pair T U) S) :=
  action_commutes (siteHom α β).toLinearMap D (fun Z => (right_pair T U Z).symm) h

lemma first_commutes {X T : Mat α} (S : Mat γ) (h : Commute X T) :
    Commute (auxHom α γ X) (pair T S) :=
  (h.map (auxHom α γ)).add_right (comm_pair X S)

lemma trR_commutes {T : Mat α} {U : Mat β} {S : Mat γ} {D : PairM (α × β) γ}
    (h : Commute D (pair (pair T U) S)) :
    Commute (action γ trRL D) (pair T S) :=
  action_commutes trRL D (trR_pair T U) h

lemma trL_commutes {T : Mat α} {U : Mat β} {S : Mat γ} {D : PairM (α × β) γ}
    (h : Commute D (pair (pair T U) S)) :
    Commute (action γ trLL D) (pair U S) :=
  action_commutes trLL D (trL_pair T U) h

lemma as_left (X : PairM α γ) :
    reindexAlgEquiv ℂ ℂ (Equiv.prodAssoc α β γ) (left α β γ X) = emb13 X := by
  ext ⟨i,j,k⟩ ⟨u,v,w⟩
  change auxHom α β (entry k w X) (i,j) (u,v) = _
  rw [auxHom_apply,kronecker_apply,entry_apply,emb13_apply,Matrix.one_apply]

lemma as_right (X : PairM β γ) :
    reindexAlgEquiv ℂ ℂ (Equiv.prodAssoc α β γ) (right α β γ X) = emb23 X := by
  ext ⟨i,j,k⟩ ⟨u,v,w⟩
  change siteHom α β (entry k w X) (i,j) (u,v) = _
  rw [siteHom_apply,kronecker_apply,entry_apply,emb23_apply,Matrix.one_apply]

lemma as_first (X : PairM α β) :
    reindexAlgEquiv ℂ ℂ (Equiv.prodAssoc α β γ) (firstTwo α β γ X) = emb12 X := by
  ext ⟨i,j,k⟩ ⟨u,v,w⟩
  change auxHom (α × β) γ X ((i,j),k) ((u,v),w) = _
  rw [auxHom_apply,kronecker_apply,emb12_apply,Matrix.one_apply]

lemma triangle (X : PairM α β) (A : PairM α γ) (B : PairM β γ) :
    trace (firstTwo α β γ X * (left α β γ A * right α β γ B)) =
    trace (right α β γ B * left α β γ A * firstTwo α β γ X) := by
  let e := Equiv.prodAssoc α β γ
  have he (Z : PairM (α × β) γ) : trace (reindexAlgEquiv ℂ ℂ e Z) = trace Z := by
    exact Kpz.Rows.Finite.trace_submatrix_equiv e.symm Z
  rw [← he,← he (right _ _ _ _ * _ * _),map_mul,map_mul,map_mul,map_mul,
    as_left,as_first,as_right,← mul_assoc,trace_triangle]

end Kpz.Yangian.Mixed
