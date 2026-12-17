import Kpz.ModeExclusion.GaugeTestRotation
import Kpz.ModeExclusion.GaugeArcSamples

/-!
# Identifying the factors of a finite observation

Both signed time samples and spatial cell products are realized by
the rows in the ordered word. The sign of a time mark decides which
end of the spatial grid it occupies.
-/
noncomputable section
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Chain
open Scatter Cut

variable {d n j : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {α β : Type} [Fintype α] [Fintype β]
  [DecidableEq α] [DecidableEq β] {R K ε N s : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]

open Shear Scatter.Cell Cut.Contact Cut.Contact.Scales Optical

variable {m : ℕ} {e : Fin m → ℝ} {η : ℝ}

open scoped Classical in
def flankSign (C : Cutoff) (e : Fin m → ℝ) (σ : Sample (Point d m)) (i : Fin σ.1) :=
  decide (σ.2 i ∈ positiveMarks C d e)

omit [Fintype β] [DecidableEq β] [DecidableEq α] [IsMarkovKernel κ] in
lemma side_factor (J : JointRows hS q Q κ) (a : Index α β j → Fin (d-1))
    (l : Index α β j → RowLabel) (b : α → Bool) (N : ℝ) (t : Bool) (w : ℝ × Ω) :
    side J a l b N t w = ∏ i : α, if b i = t then
      J.F w (a (Sum.inr i),width N (l (Sum.inr i))-1) (N*(l (Sum.inr i)).v) else 1 := by
  simp only [side,JointRows.listFactor,flank,List.map_map,Finset.prod_map_toList,
    Function.comp_def,Finset.prod_filter]

omit [DecidableEq β] [Fintype β] in
lemma ratio_sample (J : JointRows hS q Q κ) (a : Fin j × β → Fin (d-1))
    (l : Fin j × β → RowLabel) (C : Cutoff) (f : Family e η)
    (σ : Sample (Point d m)) (hg : ∀ i : Fin σ.1, σ.2 i ∈ reliable C d e) (N s : ℝ) :
    ratioAt J (colours a σ) (fun i => moved (labels l f σ i) s) (flankSign C e σ) N =
      sampled J C e N s σ := by
  classical
  funext w
  rw [ratioAt,side_factor,side_factor,map_prod,←Finset.prod_mul_distrib,sampled,
    sampleProduct,←Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hr := label_row f (hg i) N s
  dsimp only at hr
  by_cases hb : σ.2 i ∈ positiveMarks C d e <;>
    simp [flankSign,hb,oneFactor,hr,colours,labels]

omit [DecidableEq β] [IsMarkovKernel κ] in
lemma block_factor (J : JointRows hS q Q κ) (a : Fin j × β → Fin (d-1))
    (l : Fin j × β → RowLabel) (f : Family e η) (σ : Sample (Point d m))
    (N s : ℝ) (i : Fin j) :
    J.listFactor (colours a σ) (fun k => moved (labels l f σ k) s) N (block _ _ i) =
      J.listFactor a (fun k => moved (l k) s) N
        ((Finset.univ : Finset β).toList.map (fun x => (i,x))) := by
  funext w
  simp only [block,JointRows.listFactor,List.map_map,colours,labels,Function.comp_def,
    Sum.elim_inl]

end Kpz.Profile.Gauge.Chain
