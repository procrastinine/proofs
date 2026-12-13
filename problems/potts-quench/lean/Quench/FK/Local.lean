module

public import Quench.FK.Pattern
public import Quench.FK.Thermal

/-!
# Local matrices at a cut

A local matrix on a specified list of sites is tensored with the
identity off that list. Thus only the sites on the list are split
in its random-cluster test. Its bound depends on the size of the list
and is independent of the spatial volume.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Potts Matrix
variable {V J C I : Type*} [Fintype I] [Fintype J] [DecidableEq J]

/-- The matrix acts on the sites at the images of ι. -/
def extend (ι : I → J) (Y : Matrix (I → C) (I → C) ℝ) : Matrix (J → C) (J → C) ℝ :=
  fun a b => if ∀ j ∉ univ.image ι, a j = b j then Y (a ∘ ι) (b ∘ ι) else 0

/-- The sites not acted upon are identified across the cut. -/
@[instance_reducible]
def rest (p : J → V × V) (ι : I → J) := links p (univ.image ι)ᶜ

@[instance_reducible]
def active (p : J → V × V) (ι : I → J) := links (p ∘ ι) univ

theorem full (p : J → V × V) (ι : I → J) : rest p ι ⊔ active p ι = links p univ := by
  have ha : active p ι = links p (univ.image ι) := by
    apply le_antisymm
    · exact links_le.mpr fun i _ => links_le.mp le_rfl (ι i) (mem_image_of_mem _ (mem_univ i))
    · refine links_le.mpr fun j hj => ?_
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact links_le.mp (show links (p ∘ ι) univ ≤ active p ι from le_rfl) i hi
  rw [rest, ha, ← links_union]
  apply congrArg (links p)
  ext j
  simp only [mem_union, mem_compl, mem_univ, iff_true]
  exact or_iff_not_imp_left.mpr (fun h => not_not.mp h)

theorem extend_id [DecidableEq C] (ι : I → J) :
    extend ι (1 : Matrix (I → C) (I → C) ℝ) = 1 := by
  ext a b
  by_cases h : a = b
  · subst a
    simp [extend]
  rw [Matrix.one_apply, ite_eq_right h]
  unfold extend
  split
  · rename_i hr
    rw [Matrix.one_apply, ite_eq_right]
    intro hi
    apply h
    funext j
    by_cases hj : j ∈ univ.image ι
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      exact congrFun hi i
    · exact hr _ hj
  · rfl

theorem cut_extend (p : J → V × V) (ι : I → J) (Y : Matrix (I → C) (I → C) ℝ)
    (c : V → C) :
    cutValue p (extend ι Y) c =
      if rest p ι ≤ Setoid.ker c then cutValue (p ∘ ι) Y c else 0 := by
  simp only [cutValue, extend, rest, links_le, mem_compl, Setoid.ker_def]
  rfl

theorem invariant_extend (ι : I → J) (Y : Matrix (I → C) (I → C) ℝ)
    (hY : ∀ (u : Equiv.Perm C) (a b : I → C), Y (u ∘ a) (u ∘ b) = Y a b)
    (u : Equiv.Perm C) (a b : J → C) :
    extend ι Y (u ∘ a) (u ∘ b) = extend ι Y a b := by
  simp only [extend, Function.comp_apply, u.injective.eq_iff]
  split
  · exact hY u (a ∘ ι) (b ∘ ι)
  · rfl

variable [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] [Nonempty C]

omit [DecidableEq C] in
theorem local_bound (p : J → V × V) (ι : I → J) (Y : Matrix (I → C) (I → C) ℝ)
    (r : Setoid V) {L : ℝ} (hL : 0 ≤ L) (h : ∀ a b, |Y a b| ≤ L) :
    |splitTest (r ⊔ rest p ι) (active p ι) (cutValue (p ∘ ι) Y)| ≤
      q C ^ Fintype.card I * L := by
  rw [← card_univ]
  exact split_bound _ (p ∘ ι) univ hL (fun _ => h _ _)

variable {E : Type*} (P : Model V E) (r : Setoid V) (T : Finset E)

omit [Nonempty C] in
theorem local_total (p : J → V × V) (ι : I → J) (Y : Matrix (I → C) (I → C) ℝ)
    (F : (V → C) → ℝ) :
    P.spinTotal r T (fun c => F c * cutValue p (extend ι Y) c) =
      P.spinTotal (r ⊔ rest p ι) T (fun c => F c * cutValue (p ∘ ι) Y c) := by
  rw [← Model.impose]
  simp only [cut_extend, mul_ite, mul_zero]

theorem local_ratio (hq : P.q = q C) (p : J → V × V) (ι : I → J)
    (Y : Matrix (I → C) (I → C) ℝ) :
    P.spinTotal r T (cutValue p (extend ι Y)) /
      P.spinTotal (r ⊔ links p univ) T (fun _ : V → C => 1) =
    P.mean (r ⊔ links p univ) T
      (fun ω => splitTest (r ⊔ rest p ι ⊔ links P.ends ω) (active p ι) (cutValue (p ∘ ι) Y)) := by
  have h := local_total P r T p ι Y (fun _ => 1)
  simp only [one_mul] at h
  rw [h, ← full p ι, ← sup_assoc]
  exact P.insertion_eq _ _ _ hq _

end Quench.FK
