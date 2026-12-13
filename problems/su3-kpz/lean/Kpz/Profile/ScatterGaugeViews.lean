import Kpz.Profile.ScatterGaugePhysicalCut

/-!
# Any number of cuts of a common word

All observed suffixes may be compared in pairs. The model of two
disjoint lists applies to their symmetric difference, irrespective
of the number or ordering of shared labels.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Matrix MeasureTheory ProbabilityTheory Kpz.Rows.Gate Kpz.LaxFamily Kpz.Fibre Kpz.Transport
open scoped ComplexConjugate ProbabilityTheory
namespace Kpz.Profile.Gauge
open Scatter Cut

variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
  {ι : Type} [Fintype ι] [DecidableEq ι] {l : ι → RowLabel}
  {A B L M X Y C Z : List ι} {N R : ℝ}

def sectionOf (L M : List ι) := L.filter (fun i => decide (i ∈ M))

lemma mem_section (x : ι) : x ∈ sectionOf L M ↔ x ∈ L ∧ x ∈ M := by
  simp [sectionOf]

lemma section_perm (hl : L.Nodup) (hm : M.Nodup) :
    (sectionOf L M).Perm (sectionOf M L) :=
  (List.perm_ext_iff_of_nodup (hl.filter _) (hm.filter _)).mpr
    (fun i => (mem_section i).trans (and_comm.trans (mem_section i).symm))

lemma section_split (hl : L.Nodup) (hm : (A ++ B).Nodup) (hs : L ⊆ A ++ B) :
    L.Perm (sectionOf L A ++ sectionOf L B) := by
  have hd : (sectionOf L A ++ sectionOf L B).Nodup := by
    refine List.nodup_append.mpr ⟨hl.filter _,hl.filter _,fun i hi j hj h => ?_⟩
    exact (List.nodup_append.mp hm).2.2 i ((mem_section _).mp hi).2
      j ((mem_section _).mp hj).2 h
  rw [List.perm_ext_iff_of_nodup hl hd]
  intro i
  rw [List.mem_append,mem_section,mem_section,← and_or_left]
  exact ⟨fun h => ⟨h,List.mem_append.mp (hs h)⟩,And.left⟩

lemma common_of_perm (hl : (A ++ L).Nodup) (hp : (A ++ L).Perm (B ++ M)) :
    Common A L B M (sectionOf A M) (sectionOf L B) (sectionOf L M) (sectionOf A B) := by
  have hm := hp.nodup_iff.mp hl
  exact ⟨section_split hl.of_append_left hm (fun _ h => hp.mem_iff.mp (List.mem_append_left _ h)),
    section_split hl.of_append_right hm (fun _ h => hp.mem_iff.mp (List.mem_append_right _ h)),
    (section_split hm.of_append_left hl
      (fun _ h => hp.mem_iff.mpr (List.mem_append_left _ h))).trans
      ((section_perm hm.of_append_left hl.of_append_left).append
        (section_perm hm.of_append_left hl.of_append_right)),
    (section_split hm.of_append_right hl
      (fun _ h => hp.mem_iff.mpr (List.mem_append_right _ h))).trans
      ((section_perm hm.of_append_right hl.of_append_left).append
        (section_perm hm.of_append_right hl.of_append_right))⟩

structure View (d : ℕ) [NeZero d] (l : ι → RowLabel) (L : List ι) where
  left : List ι
  right : List ι
  act : (ι → Plane (Fin d)) → ι → Plane (Fin d)
  order : Reorders l L (left ++ right) act

namespace View

variable (F G : View d l L) {ν : ι → Measure (Plane (Fin d))} [∀ i, IsProbabilityMeasure (ν i)]

lemma regular (hν : Invariant ν) (hs : Separated l L) :
    Continuous F.act ∧ MeasurePreserving F.act (Measure.pi ν) (Measure.pi ν) := by
  obtain ⟨V,hV,hc,hm,_⟩ := permute_exists ν hν F.order.perm hs
  rw [F.order.unique hs hV]
  exact ⟨hc,hm⟩

def scalar (F : View d l L) (Q : Matrix (Fin d) (Fin d) ℂ) (p : ι → Plane (Fin d)) :=
  charge l Q F.right (F.act p)

theorem distance (hν : Invariant ν) (hs : Separated l L)
    {T : (ι → Plane (Fin d)) → ι → Plane (Fin d)}
    (ht : Reorders l (G.left ++ G.right) (F.left ++ F.right) T) :
    (∫ p, (F.scalar Q p - G.scalar Q p)^2 ∂Measure.pi ν) =
      ∫ p, (charge l Q F.right (T p) - charge l Q G.right p)^2 ∂Measure.pi ν := by
  have hv : T ∘ G.act = F.act := (ht.comp G.order).unique hs F.order
  obtain ⟨V,hV,hc,_⟩ := permute_exists ν hν ht.perm (hs.perm G.order.perm)
  rw [← ht.unique (hs.perm G.order.perm) hV] at hc
  have hi := (((continuous_charge l Q F.right).comp hc).sub
    (continuous_charge l Q G.right)).pow 2
  have hm := (G.regular hν hs).2
  have he := integral_map (μ := Measure.pi ν) hm.measurable.aemeasurable
    hi.aestronglyMeasurable
  rw [hm.map_eq] at he
  unfold scalar
  rw [←hv]
  exact he.symm

theorem physical (J : JointRows hS q Q κ) (a : ι → Fin (d-1))
    (g : Geometry l R N) (hl : L.Nodup) :
    let f := J.listFactor a l N
    let μ := Measure.pi (planeLaws d (Cell.height ∘ a))
    Integrable (cutDensity (f F.right) (f G.right)) (brillouin ⊗ₘ κ) ∧
    |cutVariance N κ (f F.right) (f G.right) -
      (∫ p, (F.scalar Q p - G.scalar Q p)^2 ∂μ)| ≤
      2 * costConstant Q * (1 + (Fintype.card ι : ℝ))^14 * R^15 * N^(-(1:ℝ)/6) := by
  intro f μ
  have hs := g.separated hl
  have hp := G.order.perm.symm.trans F.order.perm
  have hν := planeLaws_invariant d (Cell.height ∘ a)
  obtain ⟨T,hT,_⟩ := permute_exists _ hν hp (hs.perm G.order.perm)
  have hn := G.order.perm.nodup_iff.mp hl
  unfold μ
  rw [distance F G hν hs hT]
  exact physical_cut J a g hn (common_of_perm hn hp) hT

end View
end Kpz.Profile.Gauge
