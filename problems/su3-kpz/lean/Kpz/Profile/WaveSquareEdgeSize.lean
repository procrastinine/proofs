module

public import Kpz.Profile.WaveSquareRotorMoments
public import Kpz.Profile.WaveSquareEdgeLaw

/-!
# A single random bound on the entries of an edge

Uniform estimates on a compact spectral window are needed when comparing
different rectangle lengths. Measuring an edge by the sum of the suprema
of its entries keeps this bound continuous for the compact-open topology.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk

namespace PolynomialMoments

variable {Ω X E : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [NormedAddCommGroup E]
  {μ : Measure Ω} {ν : Measure X} {f : Ω → X} {g : X → E}

theorem pull (hg : PolynomialMoments ν g) (hf : MeasurePreserving f μ ν) :
    PolynomialMoments μ (fun x => g (f x)) := by
  refine ⟨hg.measurable.comp_quasiMeasurePreserving hf.quasiMeasurePreserving,fun k => ?_⟩
  have hh := hg.powers k
  rw [← hf.map_eq] at hh
  exact hh.comp_measurable hf.measurable

theorem push (hg : PolynomialMoments μ (fun x => g (f x))) (hf : MeasurePreserving f μ ν)
    (hm : AEStronglyMeasurable g ν) : PolynomialMoments ν g := by
  refine ⟨hm,fun k => ?_⟩
  rw [← hf.map_eq] at hm ⊢
  exact (integrable_map_measure (hm.norm.pow k) hf.measurable.aemeasurable).mpr (hg.powers k)

theorem transport [NormedSpace ℝ E] (hg : PolynomialMoments ν g) (hf : MeasurePreserving f μ ν) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  rw [← hf.map_eq] at hg ⊢
  exact (integral_map hf.measurable.aemeasurable hg.measurable).symm

end PolynomialMoments

namespace Table

variable {n : ℕ}

abbrev Window (r : ℝ) := ↥(closedBall (0:ℂ) (|r|+5))

instance window_nonempty (r : ℝ) : Nonempty (Window r) :=
  ⟨0,mem_closedBall_self (by positivity)⟩

def restrictEdge (r : ℝ) (i j : Fin n) (B : Edge n) : C(Window r,ℂ) :=
  ⟨fun z => B (i,j) z, (B (i,j)).continuous.comp continuous_subtype_val⟩

lemma restrictEdge_continuous (r : ℝ) (i j : Fin n) :
    Continuous (restrictEdge r i j) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact ((continuous_apply (i,j)).comp continuous_fst).eval
    (continuous_subtype_val.comp continuous_snd)

def size (r : ℝ) (B : Edge n) : ℝ := ∑ i, ∑ j, ‖restrictEdge r i j B‖

lemma size_pos (r : ℝ) (B : Edge n) : 0 ≤ size r B := by
  unfold size
  positivity

lemma size_continuous (r : ℝ) : Continuous (size (n:=n) r) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (restrictEdge_continuous r i j).norm

lemma entry_size (r : ℝ) (B : Edge n) (i j : Fin n) {z : ℂ} (hz : ‖z‖ ≤ |r|+5) :
    ‖value B z i j‖ ≤ size r B := by
  let x : Window r := ⟨z,mem_closedBall_zero_iff.mpr hz⟩
  apply ((restrictEdge r i j B).norm_coe_le_norm x).trans
  refine (Finset.single_le_sum (f:=fun l => ‖restrictEdge r i l B‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans ?_
  exact Finset.single_le_sum (f:=fun k => ∑ l, ‖restrictEdge r k l B‖)
    (fun _ _ => by positivity) (Finset.mem_univ i)

variable {μ : Measure (Table n)} [IsProbabilityMeasure μ]

lemma size_moments (h : Local μ) (e o : Bool) (r : ℝ) :
    PolynomialMoments μ (fun A => size r (edge e o A)) := by
  refine PolynomialMoments.sum Finset.univ (fun i =>
    PolynomialMoments.sum Finset.univ (fun j => PolynomialMoments.norm ?_))
  refine Dominated.continuous_map ?_
    (((restrictEdge_continuous r i j).comp (edge_continuous e o)).aestronglyMeasurable)
  exact (h e o (|r|+5) i j).comp (a:=fun z : Window r => z.val) (fun z _ => z.property)

end Table

end Kpz.Profile.UniformColour.Certificate.Square.Disk
