import Kpz.Profile.ScatterGaugeGeometry

/-!
# Several spatial steps in a common word

For any finite set of cells, one can choose disjoint labels such that
each cell represents the same spatial translation to any prescribed
cut variance tolerance. The comparison holds throughout the motion,
with a common lower bound on all rapidity gaps.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily
open scoped ProbabilityTheory
namespace Kpz.Profile.Gauge
open Scatter Cut Cut.Contact Cut.Contact.Scales Optical

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
  {n d m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {α : Type} [Fintype α] {N δ t Z H T : ℝ}

variable {β : Type} [Fintype β]

namespace Ruler

variable (P : Ruler d m Z δ)

def family (v : β × P.Slot → ℝ) (j : β × P.Slot) :=
  P.labels (fun i => v (j.1,i)) j.2

def cell (b : β) := P.word.map (fun i => (b,i))

def colours (hd : 2 ≤ d) (j : β × P.Slot) := P.height hd j.2

lemma mass (v : β × P.Slot → ℝ) :
    (∑ j, (P.family v j).r ^ 2) = Fintype.card β * ((d+1:ℝ)*Z) := by
  rw [Fintype.sum_prod_type]
  change (∑ _b : β, ∑ j : P.Slot, P.width j.1 ^ 2) = _
  simp only [P.slot_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

lemma cell_factor (b : β) (v : β × P.Slot → ℝ)
    (hd : 2 ≤ d) {q Q : Matrix (Fin d) (Fin d) ℂ} (J : JointRows hS q Q κ) (N t : ℝ)
    (hv : ∀ j, v j ∈ Icc (0:ℝ) (1/8)) :
    let A := P.slotSample (v := fun i => v (b,i)) (fun i => hv (b,i))
    multiplier J (A.marks hd N t) A.exponent =
      J.listFactor (P.colours hd) (fun j => moved (P.family v j) t) N (P.cell b) := by
  intro A
  unfold A
  rw [P.slot_product]
  funext p
  rw [JointRows.listFactor,JointRows.listFactor,cell,List.map_map]
  rfl

end Ruler

theorem spatial_grid (β : Type) [Fintype β] (d n : ℕ) [NeZero d] (hd : 2 ≤ d)
    {η ε : ℝ} (hz : 0 < Z) (hη : 0 < η) (he : 0 < ε) :
    ∃ (m : ℕ) (δ : ℝ) (P : Ruler d m Z δ) (v : β × P.Slot → ℝ) (B : ℝ),
      δ ≤ η ∧ (∀ j, v j ∈ Icc (1/16:ℝ) (1/8)) ∧ ∀ᶠ N : ℝ in atTop,
      ∀ t ∈ Icc (0:ℝ) 1,
        Geometry (fun i => moved (P.family v i) t) B N ∧
        ∀ {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
          {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S} (k : Fin n)
          (J : JointRows hS (S.V.T k) (normalizedProbe (S.V.T k)) κ) (b : β),
        let F := J.listFactor (P.colours hd) (fun j => moved (P.family v j) t) N (P.cell b)
        let G := Gauge.offset (Ω := Ω) (Z*N^2)
        Integrable (cutDensity F G) (brillouin ⊗ₘ κ) ∧ cutVariance N κ F G < ε := by
  obtain ⟨m,δ,P,hδ,hp⟩ := spatial_increment d n hd hz hη he
  obtain ⟨v,hi,hv⟩ := band_injection (β × P.Slot)
  have hv' (j : β × P.Slot) : v j ∈ Icc (0:ℝ) (1/8) :=
    ⟨le_trans (by norm_num) (hv j).1,(hv j).2⟩
  have hs (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (j : β × P.Slot) :
      (moved (P.family v j) t).r ≤ 1 := by
    have h := P.band (v := fun i => v (j.1,i)) (fun i => hv' (j.1,i)) j.2
    exact (h.lengths ht).2.trans (h.size.trans (P.small.trans (by norm_num)))
  obtain ⟨B,hg⟩ := (uniform_geometry hs (fun _ ht => P.ordered_injection v hv hi ht)).exists
  refine ⟨m,δ,P,v,B,hδ,hv,?_⟩
  filter_upwards [hp,eventually_ge_atTop B] with N hN hn t ht
  refine ⟨hg N hn t ht,?_⟩
  intro Ω _ κ _ S hS k J b
  have h := hN (P.slotSample (v := fun i => v (b,i)) (fun i => hv' (b,i))) t ht k J
  dsimp only at h ⊢
  rw [← P.cell_factor b v hd J N t hv']
  exact h

end Kpz.Profile.Gauge
