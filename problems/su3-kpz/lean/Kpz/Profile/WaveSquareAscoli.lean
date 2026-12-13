module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Compactness for arrays of random functions

Bounds on the size and Lipschitz constant on each closed disk give compact sets
for the topology of locally uniform convergence. For a family of probability
laws on arrays of such functions it suffices to control these bounds separately
for each coordinate and radius.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric Filter
open scoped Topology ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk

abbrev Curve := C(ℂ,ℂ)

/-- A local bound need only be verified for integer radii. -/
structure Bound (n : ℕ) (B : ℝ) (f : ℂ → ℂ) : Prop where
  size : ∀ z, ‖z‖ ≤ n → ‖f z‖ ≤ B
  lip : ∀ z w, ‖z‖ ≤ n → ‖w‖ ≤ n → dist (f z) (f w) ≤ B * dist z w

lemma bound_closed (n : ℕ) (B : ℝ) : IsClosed {f : ℂ → ℂ | Bound n B f} := by
  have h : {f : ℂ → ℂ | Bound n B f} =
      (⋂ z, ⋂ (_ : ‖z‖ ≤ n), {f | ‖f z‖ ≤ B}) ∩
        (⋂ z, ⋂ w, ⋂ (_ : ‖z‖ ≤ n), ⋂ (_ : ‖w‖ ≤ n),
          {f | dist (f z) (f w) ≤ B * dist z w}) := by
    ext f
    simp only [mem_inter_iff,mem_iInter,mem_ofPred_eq]
    exact ⟨fun h => ⟨h.size,h.lip⟩,fun h => ⟨h.1,h.2⟩⟩
  rw [h]
  exact (isClosed_iInter fun z => isClosed_iInter fun _ =>
    isClosed_le (continuous_apply z).norm continuous_const).inter
      (isClosed_iInter fun z => isClosed_iInter fun w => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => isClosed_le
          ((continuous_apply z).dist (continuous_apply w)) continuous_const)

lemma bound_equicontinuous {ι : Type*} (F : ι → ℂ → ℂ) (B : ℕ → ℝ)
    (h : ∀ i n, Bound n (B n) (F i)) : Equicontinuous F := by
  intro z
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt ‖z‖
  have hg : Continuous (fun w => B n * dist z w) :=
    continuous_const.mul (continuous_const.dist continuous_id)
  have ha : ∀ᶠ w in 𝓝 z, B n * dist z w < ε :=
    hg.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  have hb : ∀ᶠ w in 𝓝 z, ‖w‖ < n :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds hn)
  filter_upwards [ha,hb] with w hw hw' i
  exact ((h i n).lip z w hn.le hw'.le).trans_lt hw

def chart (B : ℕ → ℝ) : Set Curve := {f | ∀ n, Bound n (B n) f}

theorem chart_compact (B : ℕ → ℝ) : IsCompact (chart B) := by
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · let K := {f : ℂ → ℂ | ∀ n, Bound n (B n) f}
    have e : ContinuousMap.toFun '' chart B = K := by
      refine Subset.antisymm (image_subset_iff.mpr fun _ hf => hf) ?_
      intro f hf
      have hc := bound_equicontinuous (fun g : K => g.val) B (fun g => g.property)
      exact ⟨⟨f,hc.continuous ⟨f,hf⟩⟩,hf,rfl⟩
    rw [e]
    choose N hN using fun z : ℂ => exists_nat_gt ‖z‖
    refine (isCompact_univ_pi fun z => isCompact_closedBall (0:ℂ) (B (N z))).of_isClosed_subset ?_ ?_
    · simp only [K,ofPred_forall]
      exact isClosed_iInter fun n => bound_closed n (B n)
    · intro f hf z _
      exact mem_closedBall_zero_iff.mpr ((hf (N z)).size z (hN z).le)
  · exact bound_equicontinuous _ B (fun g => g.property)

variable {ι : Type} [Countable ι]

/-- All entries are controlled simultaneously, allowing dependence. -/
theorem tight {μ : ℕ → ProbabilityMeasure (ι → Curve)}
    (h : ∀ i : ι, ∀ n : ℕ, ∀ ε : ℝ≥0∞, 0 < ε → ∃ B : ℝ, ∀ j,
      (μ j : Measure (ι → Curve)) {f | ¬Bound n B (f i)} ≤ ε) :
    IsTightMeasureSet {((ν : ProbabilityMeasure (ι → Curve)) : Measure (ι → Curve)) |
      ν ∈ range μ} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ,hδ,hs⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' (ι × ℕ)
  choose B hB using fun i n => h i n (δ (i,n)) (hδ (i,n))
  refine ⟨univ.pi (fun i => chart (B i)), isCompact_univ_pi (fun i => chart_compact (B i)),?_⟩
  rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
  have ht : (univ.pi (fun i => chart (B i)))ᶜ ⊆
      ⋃ p : ι × ℕ, {f : ι → Curve | ¬Bound p.2 (B p.1 p.2) (f p.1)} := by
    intro f hf
    by_contra H
    exact hf (fun i _ n => by_contra fun hn => H (mem_iUnion.mpr ⟨(i,n),hn⟩))
  exact (measure_mono ht).trans ((measure_iUnion_le _).trans
    ((tsum_le_tsum fun p : ι × ℕ => hB p.1 p.2 j).trans hs.le))

end Kpz.Profile.UniformColour.Certificate.Square.Disk
