import Kpz.Profile.WaveSegmentLoss

/-!
# Splitting the variance over two inputs
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Square.Resampling

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]


/-- Two independent boundaries can be estimated separately. -/
lemma separate {g : X × Y → ℂ} (h : MemLp g 2 (μ.prod ν)) :
    energy (μ.prod ν) (fun p => g p - ∫ z, g z ∂μ.prod ν) ≤
      loss μ ν g + loss ν μ (g ∘ Prod.swap) := by
  let a := mean ν (g ∘ Prod.swap)
  have hu : MemLp (g ∘ Prod.swap) 2 (ν.prod μ) :=
    h.comp_measurePreserving Measure.measurePreserving_swap
  have ha : MemLp a 2 μ := (mean_le hu).1
  have hb : (∫ x, a x ∂μ) = ∫ z, g z ∂μ.prod ν :=
    (integral_prod _ (h.integrable (by norm_num))).symm
  rw [loss_limit h (memLp_const _)]
  apply add_le_add le_rfl
  let f := fun p : X × Y => g p - a p.1
  have hf : MemLp f 2 (μ.prod ν) := h.sub (ha.comp_measurePreserving measurePreserving_fst)
  have he : (fun y => mean μ g y - ∫ z, g z ∂μ.prod ν) =ᵐ[ν] mean μ f := by
    filter_upwards [(h.integrable (by norm_num)).prod_left_ae] with y hy
    change (∫ x, g (x,y) ∂μ) - _ = ∫ x, g (x,y) - a x ∂μ
    rw [integral_sub hy (ha.integrable (by norm_num)),hb]
  apply le_trans _ (le_of_eq (loss_eq hu).symm)
  rw [show energy (ν.prod μ) (fun p => (g ∘ Prod.swap) p - mean ν (g ∘ Prod.swap) p.2) =
    energy (μ.prod ν) f from energy_pull hf Measure.measurePreserving_swap]
  apply le_trans _ (mean_le hf).2
  exact le_of_eq (integral_congr_ae (he.mono fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h))

def flip (p : Y × X × Z) := (p.2.1,p.1,p.2.2)

lemma flip_preserving (μ : Measure X) (ν : Measure Y) (ρ : Measure Z)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    MeasurePreserving flip (ν.prod (μ.prod ρ)) (μ.prod (ν.prod ρ)) :=
  (measurePreserving_prodAssoc μ ν ρ).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id ρ)).comp
      ((measurePreserving_prodAssoc ν μ ρ).symm MeasurableEquiv.prodAssoc))

lemma mean_loss {f : X × Y × Z → ℂ} (h : MemLp f 2 (μ.prod (ν.prod ρ))) :
    loss ν ρ (mean μ f) ≤ loss ν (μ.prod ρ) (f ∘ flip) := by
  let a := mean ν (f ∘ flip)
  have hu : MemLp (f ∘ flip) 2 (ν.prod (μ.prod ρ)) :=
    h.comp_measurePreserving (flip_preserving _ _ _)
  have ha : MemLp a 2 (μ.prod ρ) := (mean_le hu).1
  apply le_trans (loss_le (mean_le h).1 (mean_le ha).1)
  let g := fun p : X × Y × Z => f p - a (p.1,p.2.2)
  have hg : MemLp g 2 (μ.prod (ν.prod ρ)) :=
    h.sub (ha.comp_measurePreserving ((MeasurePreserving.id μ).prod measurePreserving_snd))
  have he : (fun y => mean μ f y - mean μ a y.2) =ᵐ[ν.prod ρ] mean μ g := by
    have ht : ∀ᵐ p : Y × Z ∂ν.prod ρ, Integrable (fun x => a (x,p.2)) μ :=
      measurePreserving_snd.quasiMeasurePreserving.ae
        (ha.integrable (by norm_num)).prod_left_ae
    filter_upwards [(h.integrable (by norm_num)).prod_left_ae,ht] with y hy ha'
    change (∫ x, f (x,y) ∂μ) - (∫ x, a (x,y.2) ∂μ) = ∫ x, f (x,y) - a (x,y.2) ∂μ
    rw [integral_sub hy ha']
  apply le_trans _ (le_of_eq (loss_eq hu).symm)
  apply le_trans _ (le_of_eq (energy_pull hg (flip_preserving _ _ _)).symm)
  apply le_trans _ (mean_le hg).2
  exact le_of_eq (integral_congr_ae (he.mono fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h))

variable {T : Type*} [MeasurableSpace T] {η : Measure T} [IsProbabilityMeasure η]

lemma loss_split {op : X × Y → T} (ho : MeasurePreserving op (μ.prod ν) η)
    {f : T × Z → ℂ} (hf : MemLp f 2 (η.prod ρ)) :
    let g := fun p : X × Y × Z => f (op (p.1,p.2.1),p.2.2)
    loss η ρ f ≤ loss μ (ν.prod ρ) g + loss ν (μ.prod ρ) (g ∘ flip) := by
  intro g
  have hm := (ho.prod (MeasurePreserving.id ρ)).comp
    ((measurePreserving_prodAssoc μ ν ρ).symm MeasurableEquiv.prodAssoc)
  have hg : MemLp g 2 (μ.prod (ν.prod ρ)) := hf.comp_measurePreserving hm
  let b := mean ν (mean μ g)
  have hb : MemLp b 2 ρ := (mean_le (mean_le hg).1).1
  apply le_trans (loss_le hf hb)
  have hi : MemLp (fun p => f p - b p.2) 2 (η.prod ρ) :=
    hf.sub (hb.comp_measurePreserving measurePreserving_snd)
  rw [← energy_pull hi hm]
  change energy (μ.prod (ν.prod ρ)) (fun p => g p - b p.2.2) ≤ _
  have h' : MemLp (fun p : Y × Z => b p.2) 2 (ν.prod ρ) :=
    hb.comp_measurePreserving measurePreserving_snd
  rw [loss_limit hg h']
  exact add_le_add le_rfl ((loss_eq (mean_le hg).1).ge.trans (mean_loss hg))

end Kpz.Profile.UniformColour.Certificate.Square.Resampling
