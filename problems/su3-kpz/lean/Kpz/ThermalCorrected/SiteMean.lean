import Kpz.ThermalCorrected.ProductMean

/-!
# The mean over the sites outside a set

Let the energy of a chain be a sum of two parts, one on a set of sites and
one on the remaining sites. In the corresponding Gibbs state the mean over the
remaining sites sends an operator on the chain and on the registers to an
operator on the given set and the registers.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.ThermalTransport
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected

variable {d n : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- Operators on the registers and on the sites of a set. -/
def OnSites (S : Finset (Fin n)) (X : Joint α d n) : Prop := ∀ j, j ∉ S → (SU α j).Comm X

namespace OnSites
variable {S T : Finset (Fin n)} {X Y : Joint α d n}

theorem mono (h : OnSites S X) (hs : S ⊆ T) : OnSites T X := fun j hj => h j fun hh => hj (hs hh)

theorem add (h : OnSites S X) (h' : OnSites S Y) : OnSites S (X+Y) := fun j hj => (SU α j).comm_add (h j hj) (h' j hj)

theorem mul (h : OnSites S X) (h' : OnSites S Y) : OnSites S (X*Y) := fun j hj => (SU α j).comm_mul (h j hj) (h' j hj)

theorem smul (h : OnSites S X) (c : ℂ) : OnSites S (c•X) := fun j hj => (SU α j).comm_smul c (h j hj)

theorem star (h : OnSites S X) : OnSites S Xᴴ := fun j hj => adjoint_site (h j hj)

theorem neg (h : OnSites S X) : OnSites S (-X) := by
  have := h.smul (-1)
  rwa [neg_one_smul] at this

theorem sub (h : OnSites S X) (h' : OnSites S Y) : OnSites S (X-Y) := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

theorem zero : OnSites S (0 : Joint α d n) := fun _ _ _ _ => by rw [Matrix.zero_mul,Matrix.mul_zero]

theorem one : OnSites S (1 : Joint α d n) := fun _ _ _ _ => by rw [Matrix.one_mul,Matrix.mul_one]

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Joint α d n} (h : ∀ i ∈ s, OnSites S (f i)) :
    OnSites S (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem aux (F : Matrix α α ℂ) : OnSites S (auxHom α (Cfg d n) F) := fun j _ a b => by
  rw [SU_E,auxHom_apply,siteHom_apply,← mul_kronecker_mul,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,
    Matrix.one_mul,Matrix.mul_one]

/-- A matrix unit of a site is supported on this site. -/
theorem unit {j : Fin n} (hj : j ∈ S) (a b : Fin d) : OnSites S ((SU α j).E a b) := fun i hi u v => by
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  rw [SU_E,SU_E,← map_mul,← map_mul]
  exact congrArg _ (siteMU_commutes hij u v a b).symm

end OnSites

/-- Replace the letters at the sites of a set. -/
def glue (T : Finset (Fin n)) (u w : Cfg d n) : Cfg d n := fun i => if i ∈ T then u i else w i

theorem glue_insert {T : Finset (Fin n)} {j : Fin n} (hj : j ∉ T) (u w : Cfg d n) :
    glue (insert j T) u w = Function.update (glue T u w) j (u j) := by
  funext i
  by_cases hi : i = j
  · subst hi
    simp [glue]
  · rw [Function.update_of_ne hi]
    simp [glue,hi]

theorem comm_entry {Y : Obs d n} {j : Fin n} (h : (siteMU j).Comm Y) (w w' : Cfg d n) (c : Fin d) :
    Y w w' = if w j = w' j then Y (Function.update w j c) (Function.update w' j c) else 0 := by
  have h₁ (v v' : Cfg d n) (a b : Fin d) : Y v (Function.update v' j a)*(if b = v' j then 1 else 0) =
      (if a = v j then 1 else 0)*Y (Function.update v j b) v' := by
    have h₂ := congrFun (congrFun (h a b) v) v'
    rw [siteMU_E,mul_loc_apply,loc_mul_apply,Finset.sum_eq_single a,Finset.sum_eq_single b] at h₂
    · simpa [eu,Matrix.single_apply] using h₂
    · intro e _ he
      simp [eu,Matrix.single_apply,Ne.symm he]
    · exact fun h => absurd (mem_univ _) h
    · intro e _ he
      simp [eu,Matrix.single_apply,Ne.symm he]
    · exact fun h => absurd (mem_univ _) h
  split_ifs with hw
  · have h₂ := h₁ (Function.update w j c) w' c (w' j)
    rw [ite_eq_left rfl,mul_one,Function.update_self,ite_eq_left rfl,one_mul,Function.update_idem,← hw,
      Function.update_eq_self] at h₂
    exact h₂.symm
  · have h₂ := h₁ w w' (w' j) (w' j)
    rw [ite_eq_left rfl,mul_one,Function.update_eq_self,ite_eq_right (Ne.symm hw),zero_mul] at h₂
    exact h₂

theorem comm_entries {Y : Obs d n} (T : Finset (Fin n)) (h : ∀ j ∈ T, (siteMU j).Comm Y) (u w w' : Cfg d n) :
    Y w w' = if ∀ j ∈ T, w j = w' j then Y (glue T u w) (glue T u w') else 0 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have h₁ (v : Cfg d n) : glue ∅ u v = v := by
      funext i
      simp [glue]
    simp [h₁]
  | insert j T hj ih =>
    rw [ih fun i hi => h i (mem_insert_of_mem hi),glue_insert hj,glue_insert hj]
    have h₁ (v : Cfg d n) : glue T u v j = v j := by simp [glue,hj]
    have h₂ := comm_entry (h j (mem_insert_self _ _)) (glue T u w) (glue T u w') (u j)
    rw [h₁,h₁] at h₂
    by_cases ht : ∀ i ∈ T, w i = w' i
    · rw [ite_eq_left ht,h₂]
      by_cases hw : w j = w' j
      · rw [ite_eq_left hw,ite_eq_left]
        intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · exact hw
        · exact ht i hi
      · rw [ite_eq_right hw,ite_eq_right fun hh => hw (hh j (mem_insert_self _ _))]
    · rw [ite_eq_right ht,ite_eq_right fun hh => ht fun i hi => hh i (mem_insert_of_mem hi)]

section Split
variable (S : Finset (Fin n))

/-- The letters on a set of sites and on its complement. -/
def splitIndex (α : Type) (d : ℕ) : α × Cfg d n ≃ (α × ({i // i ∈ S} → Fin d)) × ({i // i ∉ S} → Fin d) :=
  (Equiv.prodCongr (Equiv.refl α) (Equiv.piEquivPiSubtypeProd (· ∈ S) fun _ => Fin d)).trans
    (Equiv.prodAssoc _ _ _).symm

def splitHom (α : Type) [Fintype α] [DecidableEq α] (d : ℕ) : Joint α d n ≃ₐ[ℂ]
    Matrix ((α × ({i // i ∈ S} → Fin d)) × ({i // i ∉ S} → Fin d)) ((α × ({i // i ∈ S} → Fin d)) × ({i // i ∉ S} → Fin d)) ℂ :=
  reindexAlgEquiv ℂ ℂ (splitIndex S α d)

theorem splitHom_apply (X : Joint α d n) (p q) :
    splitHom S α d X p q = X ((splitIndex S α d).symm p) ((splitIndex S α d).symm q) := rfl

theorem splitHom_star (X : Joint α d n) : splitHom S α d Xᴴ = (splitHom S α d X)ᴴ := (conjTranspose_reindex ..).symm

theorem splitHom_norm (X : Joint α d n) : ‖splitHom S α d X‖ = ‖X‖ := Kpz.Yangian.Cells.reindex_norm _ _

/-- The configuration with given letters on the set and on its complement. -/
def merge (x : {i // i ∈ S} → Fin d) (y : {i // i ∉ S} → Fin d) : Cfg d n :=
  (Equiv.piEquivPiSubtypeProd (· ∈ S) fun _ => Fin d).symm (x,y)

theorem merge_in (x : {i // i ∈ S} → Fin d) (y : {i // i ∉ S} → Fin d) {i : Fin n} (hi : i ∈ S) :
    merge S x y i = x ⟨i,hi⟩ := by
  simp [merge,Equiv.piEquivPiSubtypeProd_symm_apply,hi]

theorem merge_out (x : {i // i ∈ S} → Fin d) (y : {i // i ∉ S} → Fin d) {i : Fin n} (hi : i ∉ S) :
    merge S x y i = y ⟨i,hi⟩ := by
  simp [merge,Equiv.piEquivPiSubtypeProd_symm_apply,hi]

omit [Fintype α] [DecidableEq α] in
theorem splitIndex_symm (a : α) (x : {i // i ∈ S} → Fin d) (y : {i // i ∉ S} → Fin d) :
    (splitIndex S α d).symm ((a,x),y) = (a,merge S x y) := rfl

variable [NeZero d]

/-- An operator on the set and the registers is a matrix on the first factor. -/
theorem OnSites.split {X : Joint α d n} (h : OnSites S X) : ∃ B, splitHom S α d X = auxHom _ _ B := by
  classical
  let u : Cfg d n := fun _ => 0
  refine ⟨Matrix.of fun p q => X (p.1,merge S p.2 fun _ => 0) (q.1,merge S q.2 fun _ => 0),?_⟩
  ext ⟨⟨a,x⟩,y⟩ ⟨⟨b,x'⟩,y'⟩
  rw [splitHom_apply,splitIndex_symm,splitIndex_symm,auxHom_apply,kronecker_apply,Matrix.one_apply]
  have h₁ := comm_entries (Y:=block a b X) Sᶜ (fun j hj u v =>
    (commutes_site_blocks.mp (h j (mem_compl.mp hj) u v) a b).eq) u
    (merge S x y) (merge S x' y')
  have hg (v : {i // i ∈ S} → Fin d) (z : {i // i ∉ S} → Fin d) : glue Sᶜ u (merge S v z) = merge S v fun _ => 0 := by
    funext i
    by_cases hi : i ∈ S
    · rw [glue,ite_eq_right (by simpa using hi),merge_in S _ _ hi,merge_in S _ _ hi]
    · rw [glue,ite_eq_left (by simpa using hi),merge_out S _ _ hi]
  have hy : (∀ j ∈ Sᶜ, merge S x y j = merge S x' y' j) ↔ y = y' := by
    constructor
    · intro hh
      funext ⟨i,hi⟩
      have := hh i (mem_compl.mpr hi)
      rwa [merge_out S _ _ hi,merge_out S _ _ hi] at this
    · rintro rfl i hi
      rw [merge_out S _ _ (mem_compl.mp hi),merge_out S _ _ (mem_compl.mp hi)]
  rw [hg,hg] at h₁
  change X (a,merge S x y) (b,merge S x' y') = X (a,merge S x fun _ => 0) (b,merge S x' fun _ => 0)*_
  refine h₁.trans ?_
  by_cases hh : y = y'
  · rw [ite_eq_left (hy.mpr hh),ite_eq_left hh,mul_one]
    rfl
  · rw [ite_eq_right fun h => hh (hy.mp h),ite_eq_right hh,mul_zero]

/-- The matrix on the complement of an operator that acts only there. -/
def outerPart (Z : Obs d n) : Matrix ({i // i ∉ S} → Fin d) ({i // i ∉ S} → Fin d) ℂ :=
  Matrix.of fun y y' => Z (merge S (fun _ => 0) y) (merge S (fun _ => 0) y')

omit [Fintype α] in
theorem outerPart_star {Z : Obs d n} (h : Zᴴ = Z) : (outerPart S Z)ᴴ = outerPart S Z := by
  ext y y'
  exact congrFun (congrFun h _) _

theorem split_outer {Z : Obs d n} (h : ∀ j ∈ S, (siteMU j).Comm Z) :
    splitHom S α d (siteHom α _ Z) = siteHom _ _ (outerPart S Z) := by
  ext ⟨⟨a,x⟩,y⟩ ⟨⟨b,x'⟩,y'⟩
  rw [splitHom_apply,splitIndex_symm,splitIndex_symm,siteHom_apply,siteHom_apply,kronecker_apply,kronecker_apply,
    Matrix.one_apply,Matrix.one_apply]
  have h₁ := comm_entries S h (fun _ => 0) (merge S x y) (merge S x' y')
  have hg (v : {i // i ∈ S} → Fin d) (z : {i // i ∉ S} → Fin d) :
      glue S (fun _ => 0) (merge S v z) = merge S (fun _ => 0) z := by
    funext i
    by_cases hi : i ∈ S
    · rw [glue,ite_eq_left hi,merge_in S _ _ hi]
    · rw [glue,ite_eq_right hi,merge_out S _ _ hi,merge_out S _ _ hi]
  have hx : (∀ j ∈ S, merge S x y j = merge S x' y' j) ↔ x = x' := by
    constructor
    · intro hh
      funext ⟨i,hi⟩
      have := hh i hi
      rwa [merge_in S _ _ hi,merge_in S _ _ hi] at this
    · rintro rfl i hi
      rw [merge_in S _ _ hi,merge_in S _ _ hi]
  rw [hg,hg] at h₁
  change _*Z (merge S x y) (merge S x' y') = _*Z (merge S (fun _ => 0) y) (merge S (fun _ => 0) y')
  rw [h₁]
  by_cases hh : x = x'
  · subst hh
    rw [ite_eq_left (hx.mpr rfl)]
    simp
  · rw [ite_eq_right fun h => hh (hx.mp h),mul_zero,ite_eq_right fun h => hh (Prod.ext_iff.mp h).2,zero_mul]

variable (Z : Obs d n) (t : ℝ)

/-- The mean over the sites outside a set, in the Gibbs state of an energy on these sites. -/
def siteMean : Joint α d n →ₗ[ℂ] Joint α d n :=
  (splitHom S α d).symm.toLinearMap ∘ₗ (auxHom _ _).toLinearMap ∘ₗ productMean (outerPart S Z) t ∘ₗ
    (splitHom S α d).toLinearMap

theorem split_siteMean (X : Joint α d n) :
    splitHom S α d (siteMean S Z t X) = auxHom _ _ (productMean (outerPart S Z) t (splitHom S α d X)) :=
  (splitHom S α d).apply_symm_apply _

theorem siteMean_sites (X : Joint α d n) : OnSites S (siteMean S Z t X) := by
  intro j hj a b
  apply (splitHom S α d).injective
  have h : splitHom S α d ((SU α j).E a b) = siteHom _ _ (outerPart S (loc j (eu a b))) := by
    rw [SU_E]
    refine split_outer S fun i hi u v => ?_
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    exact (siteMU_commutes hij u v a b).symm
  rw [map_mul,map_mul,split_siteMean,h,auxHom_apply,siteHom_apply,← mul_kronecker_mul,← mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_one]

variable {S Z t}

theorem siteMean_left {B : Joint α d n} (h : OnSites S B) (X : Joint α d n) :
    siteMean S Z t (B*X) = B*siteMean S Z t X := by
  obtain ⟨C,hC⟩ := h.split
  apply (splitHom S α d).injective
  rw [split_siteMean,map_mul (splitHom S α d),map_mul (splitHom S α d),split_siteMean,hC,productMean_left,map_mul]

theorem siteMean_right {B : Joint α d n} (h : OnSites S B) (X : Joint α d n) :
    siteMean S Z t (X*B) = siteMean S Z t X*B := by
  obtain ⟨C,hC⟩ := h.split
  apply (splitHom S α d).injective
  rw [split_siteMean,map_mul (splitHom S α d),map_mul (splitHom S α d),split_siteMean,hC,productMean_right,map_mul]

theorem siteMean_star (hZ : Zᴴ = Z) (X : Joint α d n) : siteMean S Z t Xᴴ = (siteMean S Z t X)ᴴ := by
  apply (splitHom S α d).injective
  rw [split_siteMean,splitHom_star,splitHom_star,split_siteMean,productMean_star _ _ (outerPart_star S hZ),
    conjTranspose_auxHom]

theorem siteMean_self (hZ : Zᴴ = Z) {B : Joint α d n} (h : OnSites S B) : siteMean S Z t B = B := by
  obtain ⟨C,hC⟩ := h.split
  apply (splitHom S α d).injective
  rw [split_siteMean,hC,productMean_aux _ _ (outerPart_star S hZ)]

/-- The mean of an operator on a second set is an operator on the intersection. -/
theorem siteMean_support {T : Finset (Fin n)} {X : Joint α d n} (h : OnSites T X) :
    OnSites (S ∩ T) (siteMean S Z t X) := by
  intro j hj
  by_cases hs : j ∈ S
  · have ht : j ∉ T := fun hh => hj (mem_inter.mpr ⟨hs,hh⟩)
    intro a b
    have hu := OnSites.unit (α:=α) hs a b
    rw [← siteMean_right hu,← siteMean_left hu,h j ht a b]
  · exact siteMean_sites S Z t X j hs

theorem siteMean_norm (hZ : Zᴴ = Z) (X : Joint α d n) : ‖siteMean S Z t X‖ ≤ ‖X‖ := by
  rw [← splitHom_norm S (siteMean S Z t X),split_siteMean,← splitHom_norm S X]
  let g : Matrix (α × ({i // i ∈ S} → Fin d)) (α × ({i // i ∈ S} → Fin d)) ℂ →⋆ₐ[ℂ]
      Matrix ((α × ({i // i ∈ S} → Fin d)) × ({i // i ∉ S} → Fin d)) ((α × ({i // i ∈ S} → Fin d)) × ({i // i ∉ S} → Fin d)) ℂ :=
    { auxHom _ _ with map_star' := fun x => (conjTranspose_auxHom x).symm }
  exact (NonUnitalStarAlgHom.norm_apply_le g _).trans (productMean_norm _ _ (outerPart_star S hZ) _)

/-- The mean preserves the expectation in the product state. -/
theorem gibbs_siteMean [Nonempty α] (hZ : Zᴴ = Z) (h : ∀ j ∈ S, (siteMU j).Comm Z) {L : Joint α d n} (hL : OnSites S L)
    (hL' : Lᴴ = L) (X : Joint α d n) :
    gibbs (L+siteHom α _ Z) t (siteMean S Z t X) = gibbs (L+siteHom α _ Z) t X := by
  obtain ⟨C,hC⟩ := hL.split
  have hC' : Cᴴ = C := by
    have h₁ : auxHom _ ({i // i ∉ S} → Fin d) Cᴴ = auxHom _ _ C := by
      rw [← conjTranspose_auxHom,← hC,← splitHom_star,hL']
    have h₂ := congrArg (productMean (outerPart S Z) t) h₁
    rwa [productMean_aux _ _ (outerPart_star S hZ),productMean_aux _ _ (outerPart_star S hZ)] at h₂
  have hg (Y : Joint α d n) : gibbs (L+siteHom α _ Z) t Y = gibbs C t (productMean (outerPart S Z) t (splitHom S α d Y)) := by
    rw [← gibbs_product _ _ _ hC' (outerPart_star S hZ),← hC,← split_outer S h,← map_add]
    exact (gibbs_hom (splitHom S α d).toAlgHom _ _ _).symm
  rw [hg,hg,split_siteMean,productMean_aux _ _ (outerPart_star S hZ)]

end Split
end Kpz.ThermalCorrected
