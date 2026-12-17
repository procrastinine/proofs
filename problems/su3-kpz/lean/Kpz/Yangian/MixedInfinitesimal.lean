import Kpz.Yangian.MixedVariation

/-!
# Infinitesimal rigidity of a product of independent quadratic rows

The result concerns the two limiting centers of an exchange. An error
in the exchange obeys a mixed commutator identity. The identity first
removes the part coupling the two auxiliary factors. Opposite slopes
then remove the linear terms. The rigidity condition on each row is
used only for the two remaining constants.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Yangian.Mixed

variable {α β γ : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
  {I J : Type}

open Kpz.Profile.Cut

variable {N : ℕ} {G : LieAlg N} {V : Rep G γ}

namespace Row

variable (A : Row V α) (B : Row V β)

variable [Nonempty α] [Nonempty β] [Nonempty γ]
  {C H D K : ℝ → PairM (α × β) γ}

omit [Nonempty α] [Nonempty γ] in
lemma constant_left (ha : A.Rigid) (hc : Variation (A.total B) A.first C H)
    (h : C 1 - C 0 = 0) (hp : C 0 = left α β γ (action γ trRL (C 0))) :
    ∃ X, (∀ a, Commute X (A.T a)) ∧ ∀ t,
      C t = adM (firstTwo α β γ (auxHom α β X)) (A.first t) := by
  have hm := A.monic.map (left α β γ)
  have hh := (hc.constant hm h).2
  let Z := action γ trRL (C 0)
  have he (x) : (A.L x)ᴴ * Z = Z * A.L x := by
    apply left_injective (β:=β)
    rw [map_mul,map_mul,← left_adj,show left α β γ Z = C 0 from hp.symm]
    exact hh x
  obtain ⟨X,hX,he'⟩ := ha Z (fun a => trR_commutes (hc.symmetry 0 a)) he
  refine ⟨X,hX,fun t => ?_⟩
  rw [hc.affine.constant h t,hp]
  change left α β γ Z = _
  rw [he' t,ad_apply,map_sub,map_mul,map_mul,extend_auxHom]
  rfl

omit [Nonempty β] [Nonempty γ] in
lemma constant_right (hb : B.Rigid) (hd : Variation (A.total B) B.second D K)
    (h : D 1 - D 0 = 0) (hp : D 0 = right α β γ (action γ trLL (D 0))) :
    ∃ X, (∀ a, Commute X (B.T a)) ∧ ∀ t,
      D t = adM (firstTwo α β γ (siteHom α β X)) (B.second t) := by
  have hm := B.monic.map (right α β γ)
  have hh := (hd.constant hm h).2
  let Z := action γ trLL (D 0)
  have he (x) : (B.L x)ᴴ * Z = Z * B.L x := by
    apply right_injective (α:=α)
    rw [map_mul,map_mul,← right_adj,show right α β γ Z = D 0 from hp.symm]
    exact hh x
  obtain ⟨X,hX,he'⟩ := hb Z (fun a => trL_commutes (hd.symmetry 0 a)) he
  refine ⟨X,hX,fun t => ?_⟩
  rw [hd.affine.constant h t,hp]
  change right α β γ Z = _
  rw [he' t,ad_apply,map_sub,map_mul,map_mul,extend_auxHom]
  rfl

omit [Nonempty α] [Nonempty β] [Nonempty γ] in
lemma pair_ad (X : Mat α) (Y : Mat β) (t : ℝ) :
    adM (firstTwo α β γ (pair X Y)) (A.first t) =
      adM (firstTwo α β γ (auxHom α β X)) (A.first t) ∧
    adM (firstTwo α β γ (pair X Y)) (B.second t) =
      adM (firstTwo α β γ (siteHom α β Y)) (B.second t) := by
  constructor
  · apply ext_entry
    intro p q
    rw [aux_ad_entry,aux_ad_entry,entry_extend]
    rw [ad_apply,ad_apply,pair,add_mul,mul_add,(comm_pair _ _).eq]
    abel
  · apply ext_entry
    intro p q
    rw [aux_ad_entry,aux_ad_entry,entry_extend,ad_apply,ad_apply,pair,add_mul,mul_add,
      (comm_pair _ _).eq]
    abel

omit [Nonempty α] [Nonempty β] [Nonempty γ] in
lemma dual_of_commutator {T : I → Mat α} {L C H : ℝ → Mat α}
    (h : Variation T L C H) (hm : Monic L)
    (hs : ∀ x a, Commute (L x) (T a)) (hu : ∀ x, ∃ r : ℂ, (L x)ᴴ * L x = r • 1)
    {X : Mat α} (hx : ∀ a, Commute X (T a)) (he : ∀ t, C t = adM X (L t)) :
    ∀ t, H t = adM X (L t)ᴴ := by
  have hc := h.change hm hs hu hx
  have hh := (hc.constant hm (by simp only [he,sub_self])).1
  intro t
  simpa only [he,sub_self,neg_zero,sub_eq_zero] using hh t

omit [Nonempty α] [Nonempty γ] in
lemma fixed_left {W : PairM (α × β) γ} (h : ∃ Z, W = left α β γ Z) :
    W = left α β γ (action γ trRL W) := by
  obtain ⟨Z,rfl⟩ := h
  have e : action γ trRL (left α β γ Z) = Z := by
    apply ext_entry
    intro i j
    rw [entry_action,entry_extend,auxHom_apply]
    exact trR_kron_one _
  rw [e]

omit [Nonempty β] [Nonempty γ] in
lemma fixed_right {W : PairM (α × β) γ} (h : ∃ Z, W = right α β γ Z) :
    W = right α β γ (action γ trLL W) := by
  obtain ⟨Z,rfl⟩ := h
  have e : action γ trLL (right α β γ Z) = Z := by
    apply ext_entry
    intro i j
    rw [entry_action,entry_extend,siteHom_apply]
    change trL _ = _
    rw [trL_kron,ntr_one,one_smul]
  rw [e]

omit [Nonempty α] [Nonempty β] [Nonempty γ] in
lemma pair_comm {X : Mat α} {Y : Mat β} (hx : ∀ a, Commute X (A.T a))
    (hy : ∀ a, Commute Y (B.T a)) (a : Fin N) : Commute (pair X Y) (A.T₂ B a) :=
  (((hx a).map (auxHom α β)).add_right (comm_pair X (B.T a))).add_left
    (((comm_pair (A.T a) Y).symm).add_right ((hy a).map (siteHom α β)))

theorem infinitesimal (ha : A.Rigid) (hb : B.Rigid)
    (hc : Variation (A.total B) A.first C H) (hd : Variation (A.total B) B.second D K)
    (hop : C 1 - C 0 + (D 1 - D 0) = 0) (h : Compatible A.L B.L C D) :
    ∃ X : PairM α β, (∀ a, Commute X (A.T₂ B a)) ∧
      (∀ t, C t = adM (firstTwo α β γ X) (A.first t)) ∧
      (∀ t, D t = adM (firstTwo α β γ X) (B.second t)) ∧
      (∀ t, H t = adM (firstTwo α β γ X) (A.first t)ᴴ) ∧
      (∀ t, K t = adM (firstTwo α β γ X) (B.second t)ᴴ) := by
  obtain ⟨X,hx,hy⟩ := separate A.simple B.simple h
  have hX (a : Fin N) : Commute X (A.T₂ B a) := compatible_change A.simple B.simple hx hy
    (fun i => A.symmetry i a) (fun j => B.symmetry j a)
    (fun i => hc.symmetry i a) (fun j => hd.symmetry j a)
  have ht (a : Fin N) : Commute (firstTwo α β γ X) (A.total B a) :=
    first_commutes _ (hX a)
  let C' := fun t => C t - adM (firstTwo α β γ X) (A.first t)
  let D' := fun t => D t - adM (firstTwo α β γ X) (B.second t)
  have hc' := hc.change (A.monic.map _) (A.sym_left B) A.first_unit ht
  have hd' := hd.change (B.monic.map _) (A.sym_right B) B.second_unit ht
  have he : C' 1 - C' 0 + (D' 1 - D' 0) = 0 := by
    unfold C' D'
    linear_combination (norm := abel) hop - A.slope B hX
  have hp (t) : ∃ Z, C' t = left α β γ Z := ⟨_,sub_eq_of_eq_add' (hx t)⟩
  have hq (t) : ∃ Z, D' t = right α β γ Z := ⟨_,sub_eq_of_eq_add' (hy t)⟩
  obtain ⟨h₁,h₂⟩ := A.no_slope B hc' he hp hq
  obtain ⟨Y,hY,hY'⟩ := A.constant_left B ha hc' h₁ (fixed_left (hp 0))
  obtain ⟨Z,hZ,hZ'⟩ := A.constant_right B hb hd' h₂ (fixed_right (hq 0))
  let M := X + pair Y Z
  have hm (a) : Commute M (A.T₂ B a) := (hX a).add_left (A.pair_comm B hY hZ a)
  have hm' (a) : Commute (firstTwo α β γ M) (A.total B a) := first_commutes _ (hm a)
  have hm₁ (t) : C t = adM (firstTwo α β γ M) (A.first t) := by
    have hz := (A.pair_ad B Y Z t).1
    have e := hY' t
    rw [← hz] at e
    unfold M
    rw [map_add,ad_apply,add_mul,mul_add]
    simp only [ad_apply] at e
    linear_combination (norm := abel) e
  have hm₂ (t) : D t = adM (firstTwo α β γ M) (B.second t) := by
    have hz := (A.pair_ad B Y Z t).2
    have e := hZ' t
    rw [← hz] at e
    unfold M
    rw [map_add,ad_apply,add_mul,mul_add]
    simp only [ad_apply] at e
    linear_combination (norm := abel) e
  exact ⟨M,hm,hm₁,hm₂,
    dual_of_commutator hc (A.monic.map _) (A.sym_left B) A.first_unit hm' hm₁,
    dual_of_commutator hd (B.monic.map _) (A.sym_right B) B.second_unit hm' hm₂⟩

end Row
end Kpz.Yangian.Mixed
