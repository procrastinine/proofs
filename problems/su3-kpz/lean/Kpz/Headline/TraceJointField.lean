import Kpz.Headline.TracePlaneLimit
import Kpz.Headline.TraceVersion
import Kpz.Profile.WaveFieldDomain

/-!
# Joint measurability of the row phases at every height
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set
open scoped Topology Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell Kpz.Profile.PhaseWord
open Kpz.Profile.UniformColour

variable {d : ℕ} [NeZero d]

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω}
    {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {Q : Matrix (Fin d) (Fin d) ℂ}

open Kpz.Profile.Field

private def row (z : Domain) : RowLabel := ⟨z.2,z.1,z.1.property.1⟩

theorem Isometry.mean_square (h : Isometry D F Q) (hu : ∀ y i z, ‖F y i z‖ = 1)
    (hf : ∀ i z, Measurable (fun y => F y i z)) (i : Fin (d-1)) :
    MeanSquare D.ν (fun y (z : Domain) => F y i (z.1,z.2)) := by
  apply meanSquare_of_distinct (fun _ => hf _ _)
  intro x e he
  let l := 𝓝[{z : Domain | z.2 ≠ x.2}] x
  have hv : Tendsto (fun z => (row z).v) l (𝓝 (row x).v) :=
    continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hr : Tendsto (fun z => (row z).r) l (𝓝 (row x).r) :=
    (continuous_fst.subtype_val.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have ha : ∀ᶠ z in l, (row z).v ≠ (row x).v ∧ (row z).r ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact ⟨hz,z.1.property.2⟩
  have hlim := plane_error_limit Q (firstBlock d (height i)) hv hr x.1.property.2 ha
  have hc := eventually_nhdsWithin_iff.mp (hlim.eventually (gt_mem_nhds he))
  filter_upwards [hc] with z hz
  intro hne
  have hi := h.two_planes hu i (row z) (row x) z.1.property.2 x.1.property.2 hne
  have hi' := hi.2.trans_le (hz hne).le
  simp only [row] at hi hi'
  simp only [Field.cost]
  simp_rw [norm_sub_rev (F _ i (x.1,x.2))]
  exact ⟨hi.1,hi'⟩

private def coordOf (r : ℝ) : Ioc (0:ℝ) 1 :=
  ⟨if r ∈ Ioc (0:ℝ) 1 then r else 1,by split <;> simp_all⟩

private def labelOf (z : ℝ × ℝ) : Domain := (coordOf z.1,z.2)

private lemma label_measurable : Measurable labelOf := by
  have hm : Measurable coordOf := by
    apply Measurable.subtype_mk
    exact Measurable.ite measurableSet_Ioc measurable_id measurable_const
  exact (hm.comp measurable_fst).prodMk measurable_snd

theorem Model.version [NeZero (d-1)] {q : Matrix (Fin d) (Fin d) ℂ} (h : Model D F q) :
    ∃ G, Version D F G := by
  choose G hm hu he using fun i => (h.isometry.mean_square h.unit h.fixed i).version
    (fun z => h.fixed i _) (fun y _ => h.unit y i _)
  refine ⟨fun y i z => G i (y,labelOf z),fun y i z => hu i _,
    fun i => (hm i).comp (measurable_fst.prodMk (label_measurable.comp measurable_snd)),?_⟩
  intro i z hz
  have hx : (labelOf z).1.val = z.1 := ite_eq_left hz
  simpa only [hx,show (labelOf z).2 = z.2 from rfl,Prod.mk.eta] using he i (labelOf z)


end Kpz.Headline.Static
