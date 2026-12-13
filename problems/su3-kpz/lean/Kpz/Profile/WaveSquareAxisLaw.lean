import Kpz.Profile.WaveSquareTensorTest
import Kpz.Profile.WaveSquarePush
import Kpz.Profile.WaveSquarePhysical

/-!
# The common marginal of parallel edges

Changing from the input to the output coordinates of a rectangle
preserves the product measure of the underlying lines. Each output
therefore has the same limiting law as the parallel input. This law
depends only on its own duration.
-/

noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory Kpz.Profile.Scatter
open scoped Topology Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square Square.Disk Square.Disk.Table

variable {n : ℕ} [NeZero n] {u x t : ℝ} {T : Bool → ℝ}
  {ν : ProbabilityMeasure (Table n)}

theorem Mesh.parallel (m : Mesh n u x) (j : ℕ) (e o : Bool) :
    (m.law j).map (Table.edge e o) = (m.law j).map (Table.edge e false) := by
  apply ProbabilityMeasure.toMeasure_injective
  change (Measure.map _ _) = Measure.map _ _
  rw [← (m.physical j).map_eq,
    Measure.map_map (edge_continuous _ _).measurable (m.snapshot_measurable _),
    Measure.map_map (edge_continuous _ _).measurable (m.snapshot_measurable _)]
  let f := fun p : m.Sample j => fun i : Fin n × Fin n => (m.fine j e).curve p i.1 i.2
  change (ArrayLaw n (Fin (m.P j).count)).map (f ∘ m.source j o) =
    (ArrayLaw n (Fin (m.P j).count)).map f
  rw [← Measure.map_map (m.edge_measurable j e) (m.source_preserving j o).measurable,
    (m.source_preserving j o).map_eq]

theorem SquareLaw.input (h : SquareLaw T ν) (e : Bool) :
    RowLaw (T e) (ν.map (Table.edge e false) : Measure (Edge n)) := by
  constructor
  · exact (ae_map_iff (edge_continuous _ _).aemeasurable admissible.measurableSet).mpr
      (h.factored.mono fun _ hA => hA.special e false)
  intro m s z a b
  rw [ProbabilityMeasure.toMeasure_map,integral_map (edge_continuous _ _).aemeasurable
    (testBlock_continuous s z a b).aestronglyMeasurable]
  exact h.tests e m s (fun i => (z i,a i,b i))

theorem SquareLaw.edge_law (h : SquareLaw T ν) (ht : ∀ e, 0 ≤ T e) (e o : Bool) :
    RowLaw (T e) (ν.map (Table.edge e o) : Measure (Edge n)) := by
  obtain ⟨v,y,rfl,⟨m⟩⟩ := Mesh.exists_of_time n ht
  have he : ν.map (Table.edge e o) = ν.map (Table.edge e false) :=
    (isClosed_eq (ProbabilityMeasure.continuous_map (edge_continuous e o))
      (ProbabilityMeasure.continuous_map (edge_continuous e false))).mem_of_tendsto
        (m.converge h) (.of_forall fun j => m.parallel j e o)
  rw [he]
  exact h.input e

def axisLaw (n : ℕ) [NeZero n] (t : ℝ) : Measure (Edge n) :=
  ((Physical.law n t).map (Table.edge false false) : Measure (Edge n))

instance axis_probability : IsProbabilityMeasure (axisLaw n t) :=
  inferInstanceAs (IsProbabilityMeasure
    ((Physical.law n t).map (Table.edge false false) : Measure (Edge n)))

lemma axis_rowLaw (n : ℕ) [NeZero n] (ht : 0 ≤ t) : RowLaw t (axisLaw n t) :=
  (Physical.square n ht).input false

theorem SquareLaw.marginal (h : SquareLaw T ν) (ht : ∀ e, 0 ≤ T e) (e o : Bool) :
    MeasurePreserving (Table.edge e o) (ν : Measure (Table n)) (axisLaw n (T e)) :=
  ⟨(edge_continuous e o).measurable,(h.edge_law ht e o).unique (axis_rowLaw n (ht e))⟩

theorem SquareLaw.pair_distribution (h : SquareLaw T ν) (ht : ∀ e, 0 ≤ T e) :
    (ν : Measure (Table n)).map Table.pair = (axisLaw n (T false)).prod (axisLaw n (T true)) := by
  rw [starts_map h.independent,(h.marginal ht false false).map_eq,
    (h.marginal ht true false).map_eq]

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne

