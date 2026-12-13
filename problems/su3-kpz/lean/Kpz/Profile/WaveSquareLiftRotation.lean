module

public import Kpz.Profile.WaveSquareIncoming

/-!
# Transporting a rotation through the input coordinates

A measurable observation that is injective off a null set suffices for
transporting an exact rotation of its law. Removing the exceptional set
and all of its translates lets the lifted map and its inverse act on the
same measurable set of full measure.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure Y} {p : X → Y} {s : Set X} {t : Set Y}

private def layer (r : Y ≃ᵐ Y) (t : Set Y) : ℕ → Set Y
  | 0 => t
  | k+1 => t ∩ (r ⁻¹' layer r t k ∩ r.symm ⁻¹' layer r t k)

private lemma preserve_set {r : Y ≃ᵐ Y} (h : MeasurePreserving r μ μ)
    (ht : MeasurableSet t) (ha : ∀ᵐ y ∂μ, y ∈ t) :
    ∃ V ⊆ t, MeasurableSet V ∧ (∀ᵐ y ∂μ, y ∈ V) ∧
      ∀ y ∈ V, r y ∈ V ∧ r.symm y ∈ V := by
  have hl (j : ℕ) : MeasurableSet (layer r t j) ∧ ∀ᵐ y ∂μ, y ∈ layer r t j := by
    induction j with
    | zero => exact ⟨ht,ha⟩
    | succ j ih =>
      refine ⟨ht.inter ((ih.1.preimage r.measurable).inter
        (ih.1.preimage r.symm.measurable)),?_⟩
      filter_upwards [ha,h.quasiMeasurePreserving.ae ih.2,
        (h.symm r).quasiMeasurePreserving.ae ih.2] with y hy hs hu
      exact ⟨hy,hs,hu⟩
  refine ⟨⋂ j, layer r t j,iInter_subset _ 0,MeasurableSet.iInter (fun j => (hl j).1),
    ?_,?_⟩
  · simpa only [mem_iInter] using ae_all_iff.mpr (fun j => (hl j).2)
  intro y hy
  exact ⟨mem_iInter.mpr (fun j => (mem_iInter.mp hy (j+1)).2.1),
    mem_iInter.mpr (fun j => (mem_iInter.mp hy (j+1)).2.2)⟩

variable [StandardBorelSpace X] [MeasurableSpace.CountablySeparated Y]

private lemma lift_one {r : Y → Y} (hr : Measurable r) (hp : Measurable p)
    (hs : MeasurableSet s) (hi : InjOn p s) (ht : ∀ x ∈ s, r (p x) ∈ p '' s) :
    ∃ f : X → X, Measurable f ∧ (∀ x ∈ s, f x ∈ s ∧ p (f x) = r (p x)) ∧ ∀ x ∉ s, f x = x := by
  classical
  have ht' (x : X) (hx : x ∈ s) : ∃ y, y ∈ s ∧ p y = r (p x) := ht x hx
  let f := fun x => if hx : x ∈ s then (ht' x hx).choose else x
  have hf (x : X) (hx : x ∈ s) : f x ∈ s ∧ p (f x) = r (p x) := by
    simpa only [f,dite_eq_left hx] using (ht' x hx).choose_spec
  have ho (x : X) (hx : x ∉ s) : f x = x := by simp [f,hx]
  refine ⟨f,?_,hf,ho⟩
  intro B hB
  have hu : MeasurableSet (p '' (B ∩ s)) :=
    (hB.inter hs).image_of_measurable_injOn hp (hi.mono inter_subset_right)
  have he : f ⁻¹' B = (B \ s) ∪ (s ∩ (r ∘ p) ⁻¹' (p '' (B ∩ s))) := by
    ext x
    by_cases hx : x ∈ s
    · simp only [mem_preimage,mem_union,mem_sdiff,hx,not_true_eq_false,and_false,false_or,
        mem_inter_iff,true_and,Function.comp_apply,← (hf x hx).2]
      exact ⟨fun h => ⟨f x,⟨h,(hf x hx).1⟩,rfl⟩,fun ⟨y,hy,he⟩ =>
        hi hy.2 (hf x hx).1 he ▸ hy.1⟩
    simp [hx,ho x hx]
  rw [he]
  exact (hB.diff hs).union (hs.inter (hu.preimage (hr.comp hp)))

theorem lift_rotation {ν : Measure X} {r : Y ≃ᵐ Y}
    (hp : Measurable p) (hs : MeasurableSet s) (ha : ∀ᵐ x ∂ν, x ∈ s) (hi : InjOn p s)
    (hr : MeasurePreserving r (ν.map p) (ν.map p)) :
    ∃ f : X ≃ᵐ X, MeasurePreserving f ν ν ∧ ∀ᵐ x ∂ν, p (f x) = r (p x) := by
  have ht := hs.image_of_measurable_injOn hp hi
  have hu : ∀ᵐ y ∂ν.map p, y ∈ p '' s :=
    (ae_map_iff hp.aemeasurable ht).mpr (ha.mono fun _ hx => mem_image_of_mem _ hx)
  obtain ⟨V,hV,hm,hv,hd⟩ := preserve_set hr ht hu
  let S := s ∩ p ⁻¹' V
  have hmS : MeasurableSet S := hs.inter (hm.preimage hp)
  have hsS : S ⊆ s := inter_subset_left
  have hiS := hi.mono hsS
  have he : p '' S = V := image_inter_preimage _ _ _ |>.trans (inter_eq_right.mpr hV)
  have hS : ∀ᵐ x ∂ν, x ∈ S := ha.and ((ae_map_iff hp.aemeasurable hm).mp hv)
  obtain ⟨f,hf,hfS,hfO⟩ := lift_one r.measurable hp hmS hiS
    (fun x hx => he.symm ▸ (hd (p x) hx.2).1)
  obtain ⟨g,hg,hgS,hgO⟩ := lift_one r.symm.measurable hp hmS hiS
    (fun x hx => he.symm ▸ (hd (p x) hx.2).2)
  have hgf : Function.LeftInverse g f := by
    intro x
    by_cases hx : x ∈ S
    · apply hiS (hgS _ (hfS x hx).1).1 hx
      rw [(hgS _ (hfS x hx).1).2,(hfS x hx).2,r.symm_apply_apply]
    rw [hfO x hx,hgO x hx]
  have hfg : Function.RightInverse g f := by
    intro x
    by_cases hx : x ∈ S
    · apply hiS (hfS _ (hgS x hx).1).1 hx
      rw [(hfS _ (hgS x hx).1).2,(hgS x hx).2,r.apply_symm_apply]
    rw [hgO x hx,hfO x hx]
  let E : X ≃ᵐ X := ⟨⟨f,g,hgf,hfg⟩,hf,hg⟩
  have hr' : p ∘ f =ᵐ[ν] r ∘ p := hS.mono fun x hx => (hfS x hx).2
  refine ⟨E,⟨hf,?_⟩,hr'⟩
  change ν.map f = ν
  have hpres : (ν.map f).map p = ν.map p := by
    rw [Measure.map_map hp hf,Measure.map_congr hr',← Measure.map_map r.measurable hp,hr.map_eq]
  ext B hB
  have hu' : MeasurableSet (p '' (B ∩ S)) :=
    (hB.inter hmS).image_of_measurable_injOn hp (hiS.mono inter_subset_right)
  have eq (ρ : Measure X) (h : ∀ᵐ x ∂ρ, x ∈ S) : ρ B = ρ.map p (p '' (B ∩ S)) := by
    rw [Measure.map_apply hp hu']
    apply measure_congr
    filter_upwards [h] with x hx
    exact ⟨fun h => ⟨x,⟨h,hx⟩,rfl⟩,fun ⟨y,hy,he⟩ => hiS hy.2 hx he ▸ hy.1⟩
  have hS' := (ae_map_iff hf.aemeasurable hmS).mpr (hS.mono fun x hx => (hfS x hx).1)
  rw [eq _ hS',eq ν hS,hpres]

end Kpz.Profile.UniformColour.Certificate.Square.Disk
