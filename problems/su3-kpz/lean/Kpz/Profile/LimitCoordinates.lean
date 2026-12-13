import Kpz.Profile.WaveCoordinates
import Kpz.Profile.WaveDamping

/-!
# The conditional four-coordinate law

Pushing the common spectral probability forward to the frequency,
the two scaled Green phases and the Poisson loss gives the law used
for the comparison on the singular Brillouin measure.
-/
noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}


open Scatter.Cell
open scoped NNReal

variable {C : Cutoff} {B M N U x t L k α ε H : ℝ}

namespace JointRows

variable {J : JointRows hS q Q κ}

variable [IsMarkovKernel κ] {X : Type*} [MeasurableSpace X]
  {r : ℝ≥0} {ν : Measure X} [IsProbabilityMeasure ν] {F : ℝ × Ω → X → ℂ}

theorem Derivative.moments (g : J.Derivative C L (ε*N) N k)
    (hb : UniformBounds C d B) (hc : Constants d B L H)
    (hk : J.Regular k) (hm : 4 ≤ ε*N) (hn : 1 ≤ N) (hl : 1 ≤ log (2*N))
    (he : 0 < ε) (hu : ε < 1/4)
    (hf : Measurable (Function.uncurry F)) (hf₁ : ∀ p x, ‖F p x‖ = 1)
    (hr : ∀ p, poissonLoss r ν (F p) ≤
      |x| * N^2 * J.damping C 0 (ε*N) p + |t| * N^3 * J.damping C 1 (ε*N) p) :
    PhaseMoments q H N ε x t k
      (phaseLaw κ (J.coordinates C (ε*N) N r ν F) k) := by
  let Z := J.coordinates C (ε*N) N r ν F
  have hZ : Measurable (fun z => Z (k,z)) :=
    (J.coordinates_measurable C (ε*N) N hf).comp measurable_prodMk_left
  obtain ⟨ha,ha'⟩ := g.scaled_error hb hc hk hm hn hl he hu
  obtain ⟨hs,hs'⟩ := scaled_second hk.1 hb hc hm hn
  obtain ⟨hd,hd'⟩ := poisson_control hk.1 hb hc hm hn hf hf₁ hr
  change PhaseMoments _ _ _ _ _ _ _ (phaseLaw κ Z k)
  rw [phaseLaw_apply]
  constructor
  · rw [Measure.map_map measurable_fst hZ]
    exact hk.2.1
  · exact (integrable_map_measure (by fun_prop) hZ.aemeasurable).mpr ha
  · rw [integral_map hZ.aemeasurable (by fun_prop)]
    exact ha'
  · exact (integrable_map_measure (by fun_prop) hZ.aemeasurable).mpr hs
  · rw [integral_map hZ.aemeasurable (by fun_prop)]
    exact hs'
  · exact (integrable_map_measure (by fun_prop) hZ.aemeasurable).mpr hd
  · rw [integral_map hZ.aemeasurable (by fun_prop)]
    exact hd'.trans (low_loss_bound hc.one he hu hn x t k)

variable {m : ℕ} {R : ℝ} {Ψ : ℝ → ℝ → ℝ → ℝ}
  (J : JointRows hS q Q κ) (w : CoupledDistribution X Q Ψ m H N ε R x t)

def marked := J.field w.A w.idx (fun y => N * (w.l y).v)

omit [IsMarkovKernel κ] in
lemma marked_measurable : Measurable (Function.uncurry (J.marked w)) :=
  J.field_measurable w.quantum w.index (measurable_const.mul w.marks.rapidity)

omit [IsMarkovKernel κ] in
lemma marked_unit : ∀ p x, ‖J.marked w p x‖ = 1 := J.field_unit _ _ _

omit [IsMarkovKernel κ] in
lemma sampled_coordinates (hb : UniformBounds C d B) (hm : 4 ≤ ε*N)
    (hs : w.Samples C) :
    PhaseCoordinates w.r w.ν κ (J.marked w)
      (J.coordinates C (ε*N) N w.r w.ν (J.marked w)) x t := by
  refine ⟨J.coordinates_measurable C (ε*N) N (J.marked_measurable w),?_⟩
  filter_upwards with p
  refine ⟨rfl,?_⟩
  have h := J.combined_phase hb hm w.quantum w.index
    ((measurable_const (a := N)).mul w.marks.rapidity) MeasurableSet.univ
    (r := w.r) (ν := w.ν) (x := x) (t := t) (by rw [Measure.restrict_univ]; exact hs) p
  simp only [mem_univ,Set.ofPred_true,Measure.restrict_univ] at h
  change x * (N^2 * J.band C 0 (ε*N) p) + t * (N^3 * J.band C 1 (ε*N) p) =
    poissonPhase w.r w.ν (J.marked w p)
  rw [← mul_assoc,← mul_assoc t]
  exact h.symm

omit [IsMarkovKernel κ] in
lemma marked_loss (hb : UniformBounds C d B) (hm : 4 ≤ ε*N)
    (hn : 1 ≤ N) (hs : w.Samples C) (p : ℝ × Ω) :
    poissonLoss w.r w.ν (J.marked w p) ≤
      |x| * N^2 * J.damping C 0 (ε*N) p + |t| * N^3 * J.damping C 1 (ε*N) p :=
  J.combined_loss hb hm (zero_le_one.trans hn) w.quantum w.index
    ((measurable_const (a := N)).mul w.marks.rapidity) MeasurableSet.univ
    (by rw [Measure.restrict_univ]; exact hs) p

end JointRows

end Kpz.Profile.Cut
