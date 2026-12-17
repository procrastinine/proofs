import Kpz.ModeExclusion.GaugePacket
import Kpz.Profile.ScatterGaugeLabels
import Kpz.Profile.ScatterGaugeTimeSamples
import Kpz.Profile.ScatterGaugeColours

/-!
# Physical comparison functions for a translated spatial packet

A cell of length Z at lattice scale N has the chord given by a
translation through ZN². The off-diagonal matrix entry uses the same
chord squared, multiplied by the cosine of the time and space shift.
-/
noncomputable section
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Shear
open Scatter Scatter.Cell Cut Contact Contact.Scales Optical

variable {d n m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η N M T u x t k s B : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
  {C : Cutoff} {a : Fin (d-1)} {p : Place}
  {e : Fin m → ℝ} {i : Fin m}

open Kpz.Profile.UniformColour.Certificate.Clock

def chord {Ω : Type*} (N Z : ℝ) : ℝ × Ω → ℝ :=
  cutDensity (offset (Z*N^2)) 1

def carrier (J : JointRows hS q Q κ) (N Z x : ℝ) (w : ℝ × Ω) :=
  chord N Z w * cos (N^3*J.ω w + x*N^2*w.1)

def matrixEntry (J : JointRows hS q Q κ) (N Z x : ℝ) :=
  (∫ w, carrier J N Z x w ∂brillouin ⊗ₘ κ) / N^2

structure CarrierLimit (J : JointRows hS q Q κ) (G : ℝ → ℝ) : Prop where
  time : ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℝ in atTop, ∀ s ∈ Icc (0:ℝ) 1,
    Integrable (cutDensity (signalPhase (movingTarget J N s)) 1) (brillouin ⊗ₘ κ) ∧
    cutVariance N κ (signalPhase (movingTarget J N s)) 1 ≤ D
  space : ∀ {Z : ℝ}, 0 < Z → ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℝ in atTop,
    Integrable (chord N Z) (brillouin ⊗ₘ κ) ∧
    cutVariance N κ (offset (Z*N^2)) 1 ≤ D
  limit : ∀ {Z : ℝ}, 0 < Z → ∀ x : ℝ, Tendsto (fun N => matrixEntry J N Z x)
    atTop (𝓝 (cosineIncrement (fun p => cos (x*p)*response G p) Z))

end Kpz.Profile.Gauge.Shear

