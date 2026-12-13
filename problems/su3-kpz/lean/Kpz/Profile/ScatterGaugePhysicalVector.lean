import Kpz.Profile.ScatterGaugeSampled
import Kpz.Profile.LimitPhysicalInputs

/-!
# Current vectors from the actual signed list law

The approximation compares the physical phase, its two Green
coordinates, the random product and its expectation in the same joint
spectrum. The upper bound is uniform in both macroscopic arguments.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Cut.JointRows
open Scatter Scatter.Cell Gauge

variable {d n : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η N C x t k K : ℝ}
  {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {ν : Measure X} [IsProbabilityMeasure ν] {r : ℝ≥0}
  {κ : Kernel ℝ Ω} [IsMarkovKernel κ] {F : ℝ × Ω → X → ℂ}
  {Z : ℝ × Ω → PhaseState} {μ : Measure PhaseState} [IsProbabilityMeasure μ]
variable {B R H L : ℝ} {C : Cutoff} {m : ℕ} {Ψ : ℝ → ℝ → ℝ → ℝ} (J : JointRows hS q Q κ)

def dynamics (N x t : ℝ) (p : ℝ × Ω) :=
  Angle.unit (x*(-(N^2)*p.1) + t*(N^3*J.ω p))

def bandDynamics (C : Cutoff) (N ε x t : ℝ) (p : ℝ × Ω) :=
  Angle.unit (x*(N^2*J.band C 0 (ε*N) p) + t*(N^3*J.band C 1 (ε*N) p))

def productDynamics (w : CoupledDistribution X Q Ψ m H N ε R x t)
    (s : Sample X) (p : ℝ × Ω) := sampleProduct (J.marked w p) s

structure VectorBound (C : Cutoff) (w : CoupledDistribution X Q Ψ m H N ε R x t)
    (D : ℝ) : Prop where
  band_integrable : Integrable (cutDensity (J.dynamics N x t) (J.bandDynamics C N ε x t))
    (brillouin ⊗ₘ κ)
  band : cutVariance N κ (J.dynamics N x t) (J.bandDynamics C N ε x t) ≤ 4*D
  mean_integrable : Integrable (cutDensity (J.dynamics N x t) (meanProduct w.r w.ν (J.marked w)))
    (brillouin ⊗ₘ κ)
  mean : cutVariance N κ (J.dynamics N x t) (meanProduct w.r w.ν (J.marked w)) ≤ 2*D
  joint : Integrable (fun z : Sample X × ℝ × Ω =>
    cutDensity (J.dynamics N x t) (J.productDynamics w z.1) z.2)
      ((sampleLaw w.r w.ν).prod (brillouin ⊗ₘ κ))
  sampled_integrable : Integrable (fun s => cutVariance N κ (J.dynamics N x t)
    (J.productDynamics w s)) (sampleLaw w.r w.ν)
  sampled : (∫ s, cutVariance N κ (J.dynamics N x t) (J.productDynamics w s)
    ∂sampleLaw w.r w.ν) ≤ 2*D

private theorem raw_approximation
    (hp : Kpz.Profile.PhaseCoordinates r ν κ F Z x t) (hf₁ : ∀ p z, ‖F p z‖ = 1)
    (hd : 2 ≤ d) (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0)
    (hh' : 1 ≤ H) (hn : 1 ≤ N) (hl : 1 ≤ log (2*N))
    (he : 0 < ε) (hu : ε < 1/4) (hK : 1 ≤ K) (hK' : K ≤ N^(1/10:ℝ))
    (hg : ∀ᵐ k ∂brillouin, |k| ≤ N^(-2+1/10:ℝ) →
      PhaseMoments q H N ε x t k (phaseLaw κ Z k)) :
    Gauge.Approximation κ Z N x t (vectorBudget H N ε x t K) := by
  refine approximation_of_cost hp.1 ?_ hd hh hq ht (zero_lt_one.trans_le hh') hn he
    (by linarith only [hu]) hl hK hK' hg
  filter_upwards [hp.2] with p h
  rw [h.1]
  exact poissonLoss_nonneg r ν (hf₁ p)

theorem marked_approximation (w : CoupledDistribution X Q Ψ m H N ε R x t) (hs : w.Samples C)
    (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0)
    (hb : UniformBounds C d B) (hc : Constants d B L H)
    (hm : 4 ≤ ε*N) (hn : 1 ≤ N) (hl : 1 ≤ log (2*N))
    (he : 0 < ε) (hu : ε < 1/4) (hK : 1 ≤ K) (hK' : K ≤ N^(1/10:ℝ))
    (hg : ∀ᵐ k ∂brillouin, |k| ≤ N^(-2+1/10:ℝ) → J.Derivative C L (ε*N) N k) :
    Gauge.Approximation κ (J.coordinates C (ε*N) N w.r w.ν (J.marked w))
      N x t (vectorBudget H N ε x t K) := by
  have hf := J.marked_measurable w
  have hf₁ := J.marked_unit w
  have hp := J.sampled_coordinates w hb hm hs
  have hr := J.marked_loss w hb hm hn hs
  have hg' := J.moments_ae hh ht hq hb hc hm hn hl he hu hg hf hf₁ hr
  exact raw_approximation hp hf₁ S.two_le hh ht hq hc.one hn hl he hu hK hK' hg'

theorem to_vector_bound (w : CoupledDistribution X Q Ψ m H N ε R x t) (hs : w.Samples C)
    (hb : UniformBounds C d B) (hm : 4 ≤ ε*N) {D : ℝ}
    (ha : Gauge.Approximation κ (J.coordinates C (ε*N) N w.r w.ν (J.marked w)) N x t D) :
    J.VectorBound C w D := by
  have hf := J.marked_measurable w
  have hf₁ := J.marked_unit w
  have hp := J.sampled_coordinates w hb hm hs
  obtain ⟨hi,h₁⟩ := ha.undamped
  obtain ⟨hj,h₂⟩ := ha.averaged hp hf hf₁
  obtain ⟨hi',hj',h₃⟩ := ha.sampled hp hf hf₁
  constructor
  · exact hi
  · exact h₁
  · exact hj
  · exact h₂
  · exact hi'
  · exact hj'
  · exact h₃

end Kpz.Profile.Cut.JointRows
