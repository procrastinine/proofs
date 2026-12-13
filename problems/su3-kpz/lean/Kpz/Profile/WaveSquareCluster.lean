import Kpz.Profile.WaveSquareTable
import Kpz.Profile.WaveSquareFine
import Kpz.Profile.WaveSquareRailLimit

/-!
# The joint limit of the four edges

Both orderings have product Haar law. Each individual entry therefore
satisfies the same analytic estimates before and after reordering. Joint
compactness preserves the deterministic identities between the orderings.
-/

noncomputable section

open Matrix Filter Metric MeasureTheory Kpz.Profile.Scatter
open scoped Topology ENNReal Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Mesh

open Square Square.Disk

variable {n : ℕ} [NeZero n] {u x : ℝ} (m : Mesh n u x)

abbrev Sample (j : ℕ) := Fin (m.P j).count → Plane (Fin n)

def labels (j : ℕ) (e : Bool) := if e then (m.P j).M else (m.P j).L

def length (u x : ℝ) (e : Bool) := if e then Clock.right u x else Clock.left u x

lemma fine (j : ℕ) (e : Bool) :
    Rail.Fine j (m.P j).s (rapidity e) (m.labels j e) := by
  obtain ⟨-,-,hW,hL,hM⟩ := m.fits j
  have hd := List.nodup_append.mp (m.P j).rect.distinct
  cases e
  · exact ⟨hd.1,fun i _ => hW i,hL⟩
  · exact ⟨hd.2.1,fun i _ => hW i,hM⟩

lemma duration_eq (j : ℕ) (e : Bool) :
    duration n (m.P j).s (m.labels j e) = length u x e := by
  cases e
  · exact (m.fits j).1
  · exact (m.fits j).2.1

def source (j : ℕ) (o : Bool) : m.Sample j → m.Sample j :=
  if o then (m.P j).rect.map else id

lemma source_preserving (j : ℕ) (o : Bool) :
    MeasurePreserving (m.source j o)
      (ArrayLaw n (Fin (m.P j).count)) (ArrayLaw n (Fin (m.P j).count)) := by
  cases o
  · exact MeasurePreserving.id _
  · exact (m.P j).rect.uniform

def snapshot (j : ℕ) (p : m.Sample j) : Table n := fun i =>
  (m.fine j i.1).curve (m.source j i.2.1 p) i.2.2.1 i.2.2.2

lemma snapshot_measurable (j : ℕ) : Measurable (m.snapshot j) :=
  Measurable.of_eval fun i : Address n =>
    ((m.fine j i.1).measurable i.2.2.1 i.2.2.2).comp (m.source_preserving j i.2.1).measurable

lemma snapshot_read (j : ℕ) (p : m.Sample j) (e o : Bool)
    {z : ℂ} (hz : ‖z‖ ≤ Rail.reach j) :
    (m.snapshot j p).read e o z =
      Rail.path (m.P j).s (rapidity e) (m.labels j e) (m.source j o p) z :=
  Matrix.ext fun a c => (m.fine j e).inside _ a c hz

def law (j : ℕ) : ProbabilityMeasure (Table n) :=
  ProbabilityMeasure.map
    (⟨ArrayLaw n (Fin (m.P j).count),inferInstance⟩ : ProbabilityMeasure (m.Sample j))
      (m.snapshot j)

lemma physical (j : ℕ) :
    MeasurePreserving (m.snapshot j) (ArrayLaw n (Fin (m.P j).count)) (m.law j) :=
  ⟨m.snapshot_measurable j,rfl⟩

lemma marginal (j : ℕ) (e o : Bool) (a c : Fin n) :
    MeasurePreserving (fun A : Table n => A (e,o,a,c)) (m.law j)
      ((ArrayLaw n (Fin (m.P j).count)).map (fun p => (m.fine j e).curve p a c)) := by
  have hh := (m.fine j e).measurable a c
  have hm := measurable_pi_apply (X := fun _ : Address n => Curve) (e,o,a,c)
  refine ⟨hm,?_⟩
  rw [← (m.physical j).map_eq,Measure.map_map hm (m.snapshot_measurable j)]
  change (ArrayLaw n (Fin (m.P j).count)).map
    ((fun p => (m.fine j e).curve p a c) ∘ m.source j o) = _
  rw [← Measure.map_map hh (m.source_preserving j o).measurable,
    (m.source_preserving j o).map_eq]

theorem cluster_along (ψ : ℕ → ℕ) :
    ∃ ν : ProbabilityMeasure (Table n), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto ((m.law ∘ ψ) ∘ φ) atTop (𝓝 ν) := by
  apply Disk.cluster
  rintro ⟨e,o,a,c⟩ k
  obtain ⟨C,hC,h⟩ := Rail.Fine.control n k (length u x e)
  refine ⟨C,hC,?_⟩
  intro B hB k'
  let j := ψ k'
  have ht := Disk.exceptional_measurable k (64*B)
  refine ((m.marginal j e o a c).measure_preimage ht.nullMeasurableSet).trans_le ?_
  rw [Measure.map_apply ((m.fine j e).measurable a c) ht]
  exact h B hB (m.fine j e) (m.duration_eq j e) a c

theorem cluster :
    ∃ ν : ProbabilityMeasure (Table n), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (m.law ∘ φ) atTop (𝓝 ν) := m.cluster_along id

theorem bound (k : ℕ) (R : ℝ) (i : Address n) :
    ∃ C : ℝ, 0 < C ∧ ∀ j z, ‖z‖ ≤ R →
      (∫ A : Table n, ‖A i z‖^(2*k) ∂(m.law j : Measure (Table n))) ≤ C := by
  obtain ⟨e,o,a,c⟩ := i
  obtain ⟨C,hC,h⟩ := Rail.Fine.even n k R (length u x e)
  refine ⟨C,hC,?_⟩
  intro j z hz
  let f := fun g : Curve => ‖g z‖^(2*k)
  have hf : Measurable f := (ContinuousMap.measurable_eval z).norm.pow_const _
  have he := integral_map (μ := (m.law j : Measure (Table n)))
    (m.marginal j e o a c).measurable.aemeasurable (f := f) hf.aestronglyMeasurable
  refine he.symm.trans_le ?_
  rw [(m.marginal j e o a c).map_eq,integral_map
    ((m.fine j e).measurable a c).aemeasurable hf.aestronglyMeasurable]
  exact h (m.fine j e) (m.duration_eq j e) z hz a c

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Mesh
