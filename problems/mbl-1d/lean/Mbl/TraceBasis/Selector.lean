module

public import Mbl.TraceBasis.Iteration
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# Measurable choices with compact parameter spaces

An inequality which is continuous in a compact metric parameter
and measurable in the environment has a measurable choice whenever
there is a solution in every environment. We use a dense sequence
to test feasibility and choose a sequence of measurable approximants
that stays near the feasible set while moving a summable distance.
A countable discrete parameter may also be selected.
-/

@[expose] public section

noncomputable section

namespace Mbl.TraceBasis

open Filter TopologicalSpace
open scoped Topology

variable {Ω Y : Type*} [MeasurableSpace Ω] [MetricSpace Y]
    [CompactSpace Y] [SecondCountableTopology Y] [Nonempty Y]
    {f : Ω → Y → ℝ}

namespace Selector

/-- Compact feasibility reduces to countably many scalar tests. -/
theorem feasible (hc : ∀ x, Continuous (f x)) (hm : ∀ y, Measurable (fun x => f x y)) :
    MeasurableSet {x | ∃ y, f x y ≤ 0} := by
  have he : {x | ∃ y, f x y ≤ 0} =
      ⋂ n : ℕ, ⋃ j : ℕ, {x | f x (denseSeq Y j) < 1 / ((n : ℝ) + 1)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · rintro ⟨y, hy⟩ n
      exact (denseRange_denseSeq Y).exists_mem_open
        (isOpen_lt (hc x) (continuous_const (y := 1 / ((n : ℝ) + 1))))
        ⟨y, hy.trans_lt (by positivity)⟩
    · intro h
      obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty (hc x).continuousOn
      refine ⟨y, le_of_not_gt fun hp => ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hp
      obtain ⟨j, hj⟩ := h n
      exact not_lt_of_ge (hy (Set.mem_univ (denseSeq Y j))) (hj.trans hn)
  rw [he]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ =>
    measurableSet_lt (hm _) measurable_const

/-- Existence of a solution within a closed ball is also measurable. -/
theorem nearby (hc : ∀ x, Continuous (f x)) (hm : ∀ y, Measurable (fun x => f x y))
    (u : Y) (r : ℝ) :
    MeasurableSet {x | ∃ y, f x y ≤ 0 ∧ dist u y ≤ r} := by
  have he := feasible (f := fun x y => max (f x y) (dist u y - r))
    (fun x => (hc x).max ((continuous_const.dist continuous_id).sub continuous_const))
    (fun y => (hm y).max measurable_const)
  simpa only [max_le_iff, sub_nonpos] using he

variable [MeasurableSpace Y] [BorelSpace Y]

omit [CompactSpace Y] [BorelSpace Y] in
/-- Measurable choice from a prescribed dense sequence. -/
lemma pick {P : Ω → Y → Prop} (hp : ∀ y, MeasurableSet {x | P x y})
    (he : ∀ x, ∃ j, P x (denseSeq Y j)) :
    ∃ u : Ω → Y, Measurable u ∧ ∀ x, P x (u x) := by
  classical
  exact ⟨fun x => denseSeq Y (Nat.find (he x)),
    Measurable.find (f := fun n _ => denseSeq Y n) (p := fun n x => P x (denseSeq Y n))
      (fun _ => measurable_const) (fun _ => hp _) he, fun x => Nat.find_spec (he x)⟩

/-- A measurable approximation within r of some exact solution. -/
def Close (f : Ω → Y → ℝ) (r : ℝ) (u : Ω → Y) : Prop :=
  Measurable u ∧ ∀ x, ∃ y, f x y ≤ 0 ∧ dist (u x) y ≤ r

omit [BorelSpace Y] in
lemma start (hc : ∀ x, Continuous (f x)) (hm : ∀ y, Measurable (fun x => f x y))
    (he : ∀ x, ∃ y, f x y ≤ 0) : ∃ u, Close f 1 u := by
  refine pick (P := fun x z => ∃ y, f x y ≤ 0 ∧ dist z y ≤ 1)
    (fun z => nearby hc hm z 1) ?_
  intro x
  obtain ⟨y, hy⟩ := he x
  obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq Y) y 1 zero_lt_one
  exact ⟨j, y, hy, (dist_comm _ _).trans_le hj.le⟩

lemma improve (hc : ∀ x, Continuous (f x)) (hm : ∀ y, Measurable (fun x => f x y))
    {r s : ℝ} (hs : 0 < s) {v : Ω → Y} (hv : Close f r v) :
    ∃ u, Close f s u ∧ ∀ x, dist (v x) (u x) ≤ r + s := by
  let P (x : Ω) (z : Y) :=
    (∃ y, f x y ≤ 0 ∧ dist z y ≤ s) ∧ dist (v x) z ≤ r + s
  have hp (z : Y) : MeasurableSet {x | P x z} :=
    (nearby hc hm z s).inter (measurableSet_le (hv.1.dist measurable_const) measurable_const)
  have he (x : Ω) : ∃ j, P x (denseSeq Y j) := by
    obtain ⟨y, hy, hd⟩ := hv.2 x
    obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq Y) y s hs
    exact ⟨j, ⟨y, hy, (dist_comm _ _).trans_le hj.le⟩,
      (dist_triangle _ y _).trans (add_le_add hd hj.le)⟩
  obtain ⟨u, hu, hu'⟩ := pick hp he
  exact ⟨u, ⟨hu, fun x => (hu' x).1⟩, fun x => (hu' x).2⟩

/-- A continuous constraint on a compact metric space admits a
measurable choice, even if the constraint has no strict solution. -/
theorem compact (hc : ∀ x, Continuous (f x)) (hm : ∀ y, Measurable (fun x => f x y))
    (he : ∀ x, ∃ y, f x y ≤ 0) :
    ∃ u : Ω → Y, Measurable u ∧ ∀ x, f x (u x) ≤ 0 := by
  let r (n : ℕ) := 1 / (2 : ℝ)^n
  let E (n : ℕ) := {v : Ω → Y // Close f (r n) v}
  obtain ⟨v, hv⟩ := start hc hm he
  have step (n : ℕ) (w : E n) :
      ∃ u : E (n+1), ∀ x, dist (w.val x) (u.val x) ≤ (3:ℝ)/2/2^n := by
    obtain ⟨u, hu, hd⟩ := improve hc hm (s := r (n+1)) (by unfold r; positivity) w.prop
    refine ⟨⟨u, hu⟩, fun x => (hd x).trans_eq ?_⟩
    unfold r
    rw [pow_succ]
    ring
  let V : ∀ n, E n := Nat.rec (motive := E)
    ⟨v, by simpa [r] using hv⟩ (fun n w => (step n w).choose)
  have ht (x : Ω) : ∃ u, Tendsto (fun n => (V n).val x) atTop (𝓝 u) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two fun n =>
      (step n (V n)).choose_spec x)
  choose u hu using ht
  refine ⟨u, measurable_of_tendsto_metrizable (fun n => (V n).prop.1)
    (tendsto_pi_nhds.mpr hu), fun x => ?_⟩
  choose z hz hd using fun n => (V n).prop.2 x
  have hr : Tendsto r atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  have ht' : Tendsto z atTop (𝓝 (u x)) := (hu x).congr_dist
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr (fun _ => dist_nonneg) hd)
  exact le_of_tendsto (((hc x).tendsto _).comp ht') (Eventually.of_forall hz)

/-- A countable set of discrete parameters can be included in the choice. -/
theorem countable_compact {L : Type*} [Countable L] [Nonempty L] [MeasurableSpace L]
    {g : Ω → L → Y → ℝ} (hc : ∀ x l, Continuous (g x l))
    (hm : ∀ l y, Measurable (fun x => g x l y)) (he : ∀ x, ∃ l y, g x l y ≤ 0) :
    ∃ (l : Ω → L) (u : Ω → Y), Measurable l ∧ Measurable u ∧ ∀ x, g x (l x) (u x) ≤ 0 := by
  classical
  obtain ⟨b, hb⟩ := exists_surjective_nat L
  let P (x : Ω) (n : ℕ) := ∃ y, g x (b n) y ≤ 0
  have hp (x : Ω) : ∃ n, P x n := by
    obtain ⟨l, y, hy⟩ := he x
    obtain ⟨n, rfl⟩ := hb l
    exact ⟨n, y, hy⟩
  let N (x : Ω) := Nat.find (hp x)
  have hn : Measurable N := measurable_find hp fun n => feasible
    (f := fun x => g x (b n)) (fun x => hc x _) (hm _)
  have hg (y : Y) : Measurable (fun x => g x (b (N x)) y) :=
    (measurable_from_prod_countable_left
      (f := fun p : Ω × ℕ => g p.1 (b p.2) y) (fun n => hm (b n) y)).comp
      (measurable_id.prodMk hn)
  obtain ⟨u, hu, h⟩ := compact (f := fun x => g x (b (N x)))
    (fun x => hc x _) hg (fun x => Nat.find_spec (hp x))
  exact ⟨_, u, (measurable_of_countable b).comp hn, hu, h⟩

end Selector

end Mbl.TraceBasis
