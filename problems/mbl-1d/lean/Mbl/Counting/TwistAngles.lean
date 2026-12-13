module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Uniform continuity of transfer characteristics at zero twist

When the overlap with the invariant subspace is positive on a set of
angles of positive measure, the spatial mean of the translated invariant
vectors can be tested at one finite length. On a smaller positive measure
set these finitely many vectors are close to one another. The Steinhaus
theorem then supplies an entire neighborhood of zero as differences of
angles. This avoids any quantitative assumption on spatial mixing.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.Twist

open MeasureTheory Filter Set TopologicalSpace
open scoped Pointwise Topology

private lemma some_positive {S : Set ℝ} (hS : 0 < volume S)
    (U : ℕ → Set ℝ) (h : ∀ a ∈ S, ∃ i, a ∈ U i) : ∃ i, 0 < volume (U i) := by
  by_contra! hf
  have h0 := measure_iUnion_null (μ := volume) (s := U)
    (fun n => le_antisymm (hf n) bot_le)
  have hi : S ⊆ ⋃ n, U n := fun a ha => mem_iUnion.mpr (h a ha)
  exact hS.ne' (measure_mono_null hi h0)

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [SecondCountableTopology E] [OpensMeasurableSpace E] [Nonempty E]

/-- On a fixed positive measure set, every sufficiently small increment
can be obtained between two angles whose vector values are close. -/
theorem near_pair {v : ℝ → E} (hv : Measurable v)
    {S : Set ℝ} (hm : MeasurableSet S) (hS : 0 < volume S)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ h : ℝ in 𝓝 0, ∃ a ∈ S, dist (v (a+h)) (v a) < r := by
  let U := fun n => S ∩ {a : ℝ | dist (v a) (denseSeq E n) < r/2}
  obtain ⟨n,hn⟩ := some_positive hS U fun a ha => by
    obtain ⟨i,hi⟩ := (denseRange_denseSeq E).exists_dist_lt (v a) (half_pos hr)
    exact ⟨i,ha,hi⟩
  have hU : MeasurableSet (U n) :=
    hm.inter (measurableSet_lt (hv.dist measurable_const) measurable_const)
  filter_upwards [Measure.sub_mem_nhds_zero_of_addHaar_pos volume (U n) hU hn] with h hh
  obtain ⟨b,hb,a,ha,he⟩ := Set.mem_sub.mp hh
  refine ⟨a,ha.1,?_⟩
  rw [← he, add_sub_cancel]
  exact (dist_triangle_right (v b) (v a) (denseSeq E n)).trans_lt
    ((add_lt_add hb.2 ha.2).trans_eq (add_halves r))

/-- The error e n a is the defect in the spatial average of the left
products of the invariant vectors. The function F is a nonnegative loss
in the characteristic function. The comparison holds whenever the first
n+1 translates at nearby angles are within r of one another. -/
theorem continuity {B : ℕ → ℝ → E} {F : ℝ → ℝ → ℝ} {e : ℕ → ℝ → ℝ}
    {f : ℝ → ℝ} (hB : ∀ k, Measurable (B k)) (hf : Measurable f)
    (hpos : 0 < volume {a | 0 < f a})
    (he : ∀ n, Measurable (e n))
    (hlim : ∀ a, Tendsto (fun n => e n a) atTop (𝓝 0))
    (hcomp : ∀ (n : ℕ) (a h r : ℝ), 0 < r →
      (∀ k ≤ n, dist (B k (a+h)) (B k a) < r) →
      ∀ t, f a * F h t ≤ 4*r^2 + 4*e n a) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝 (0:ℝ), ∀ t, F h t < ε := by
  intro ε hε
  obtain ⟨m,hm⟩ := some_positive hpos
    (fun n => {a | 1 / ((n:ℝ)+1) < f a}) (fun a ha => by
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < f a from ha)
      exact ⟨n,hn⟩)
  let c := 1 / ((m:ℝ)+1)
  have hc : 0 < c := by unfold c; positivity
  let δ := c * ε / 16
  have hδ : 0 < δ := by unfold δ; positivity
  let S := fun n => {a | c < f a} ∩ {a | e n a < δ}
  obtain ⟨n,hn⟩ := some_positive hm S fun a ha => by
    obtain ⟨i,hi⟩ := ((hlim a).eventually_lt_const hδ).exists
    exact ⟨i,ha,hi⟩
  have hs : MeasurableSet (S n) :=
    (measurableSet_lt measurable_const hf).inter (measurableSet_lt (he n) measurable_const)
  let v := fun (a : ℝ) (k : Fin (n+1)) => B k a
  have hv : Measurable v := Measurable.of_eval fun k => hB k
  have hr := Real.sqrt_pos.mpr hδ
  filter_upwards [near_pair hv hs hn hr] with h hh
  obtain ⟨a,ha,hv⟩ := hh
  have hv' : ∀ k ≤ n, dist (B k (a+h)) (B k a) < √δ :=
    fun k hk => (dist_pi_lt_iff hr).mp hv ⟨k,Nat.lt_succ_of_le hk⟩
  have hca : c < f a := ha.1
  have hda : e n a < δ := ha.2
  intro t
  have hb := hcomp n a h _ hr hv' t
  rw [Real.sq_sqrt hδ.le] at hb
  apply lt_of_mul_lt_mul_left _ (hc.trans hca).le
  have hd : 16 * δ = c * ε := by unfold δ; ring
  linarith only [hδ,hb,hda,hd,mul_lt_mul_of_pos_right hca hε]

end Mbl.Counting.Twist
