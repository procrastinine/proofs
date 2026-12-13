import Kpz.Profile.WaveSquareExistence
import Kpz.Profile.WaveSquareVarying

/-!
# Uniform moments in the limiting distribution

The laws of the finite curves and their weak limits have every even
entry moment bounded uniformly on each fixed complex disk. Products
can therefore be evaluated at moving parameters.
-/

noncomputable section

open Matrix Filter Metric MeasureTheory Kpz.Profile.Scatter
open scoped Topology ENNReal ComplexConjugate Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk

variable {n : ℕ} {μ : ℕ → ProbabilityMeasure (Table n)} {ν : ProbabilityMeasure (Table n)}

def UniformEntries (μ : ℕ → ProbabilityMeasure (Table n)) : Prop :=
  ∀ k : ℕ, ∀ R : ℝ, ∀ i : Address n, ∃ C : ℝ, ∀ j z, ‖z‖ ≤ R →
    Integrable (fun A : Table n => ‖A i z‖^(2*k)) (μ j : Measure (Table n)) ∧
      (∫ A : Table n, ‖A i z‖^(2*k) ∂(μ j : Measure (Table n))) ≤ C

lemma UniformEntries.along (h : UniformEntries μ) (φ : ℕ → ℕ) :
    UniformEntries (μ ∘ φ) := by
  intro k R i
  obtain ⟨C,hC⟩ := h k R i
  exact ⟨C,fun j => hC (φ j)⟩

lemma UniformEntries.limit (h : UniformEntries μ) (ht : Tendsto μ atTop (𝓝 ν)) :
    UniformEntries (fun _ => ν) := by
  intro k R i
  obtain ⟨C,hC⟩ := h k R i
  refine ⟨C,?_⟩
  intro _ z hz
  have he : Continuous (fun A : Table n => ‖A i z‖^(2*k)) :=
    (((continuous_eval_const z).comp (continuous_apply i)).norm.pow (2*k))
  exact weak_moment ht he (fun _ => by positivity) (.of_forall fun j => (hC j z hz).1)
    (.of_forall fun j => (hC j z hz).2)

lemma UniformEntries.entry (h : UniformEntries μ) (i : Address n)
    {z : ℕ → ℂ} {R : ℝ} (hz : ∀ j, ‖z j‖ ≤ R) :
    Powers μ (fun j A => A i (z j)) := by
  refine ⟨fun j => ((continuous_eval_const (z j)).comp (continuous_apply i)).measurable,?_⟩
  intro k
  obtain ⟨C,hC⟩ := h k R i
  exact ⟨C,.of_forall fun j => hC j _ (hz j)⟩

end Kpz.Profile.UniformColour.Certificate.Square.Disk

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square Square.Disk

variable {n : ℕ} [NeZero n] {u x : ℝ} {T : Bool → ℝ}
  {ν : ProbabilityMeasure (Table n)}

theorem Mesh.entries (m : Mesh n u x) : UniformEntries m.law := by
  intro k R i
  obtain ⟨C,_,hC⟩ := m.bound k R i
  refine ⟨C,?_⟩
  intro j z hz
  refine ⟨?_,hC j z hz⟩
  obtain ⟨e,o,a,c⟩ := i
  have he : Measurable (fun g : Disk.Curve => ‖g z‖^(2*k)) :=
    (ContinuousMap.measurable_eval z).norm.pow_const _
  have hm := m.marginal j e o a c
  have hi := (integrable_map_measure (μ := (m.law j : Measure (Table n)))
    he.aestronglyMeasurable hm.measurable.aemeasurable)
  apply hi.mp
  rw [hm.map_eq]
  apply (integrable_map_measure he.aestronglyMeasurable
    ((m.fine j e).measurable a c).aemeasurable).mpr
  exact Coherent.integrable_cont
    (((Rail.continuous (s := (m.P j).s) (b := rapidity e)
      (z := Disk.clip (Rail.reach j) z) (L := m.labels j e)).matrix_elem a c).norm.pow (2*k))

theorem SquareLaw.entries (h : SquareLaw T ν) (hT : ∀ e, 0 ≤ T e) :
    UniformEntries (fun _ => ν) := by
  obtain ⟨v,x,hl,hr⟩ := Mesh.coordinates (hT false) (hT true)
  obtain ⟨m⟩ := Mesh.exists_of_lengths n ((hT false).trans hl.symm.le) ((hT true).trans hr.symm.le)
  have he : Mesh.length v x = T := by funext e; cases e; exact hl; exact hr
  exact m.entries.limit (m.converge (he.symm ▸ h))

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
