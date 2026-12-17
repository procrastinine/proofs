import Kpz.ModeExclusion.GaugeCarrierFourier
import Kpz.ModeExclusion.GaugeCarrierBounds

/-!
# The carrier limit for any joint spectral representation of the chain

Only the frequency marginal of the joint representation is used. The
result applies to any nonzero traceless Hermitian spin used in that
representation, independently of the spin used to define the profile.
-/

noncomputable section
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Shear
open Scatter Scatter.Cell Cut Contact Contact.Scales Optical

variable {d n : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {N x t Z : ℝ} {G : ℝ → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]

open Kpz.Profile.UniformColour.Certificate.Clock

theorem matrixEntry_limit (hg : StrongLimit q G) (hd : 2 ≤ d)
    (hh : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) (J : JointRows hS q Q κ) (Z x : ℝ) :
    Tendsto (fun N => matrixEntry J N Z x)
      atTop (𝓝 (cosineIncrement (fun p => cos (x*p)*response G p) Z)) := by
  let _ : NeZero (d-1) := ⟨by omega⟩
  have hl (y : ℝ) := (hg.classical_phase hd hh h₀ ht smoothCutoff).physical_tendsto y 1
  have he := ((hl (x+Z)).add (hl (x-Z))).sub ((hl x).const_mul 2)
  simp only [scaledGamma_one] at he
  rw [Rectangular.difference_formula (hg.integrable hd hh h₀ ht) hg.response_continuous
    (hg.response_bounds hd hh h₀ ht)] at he
  exact he.congr fun N => (matrixEntry_eq J hd hh h₀ ht N Z x).symm

theorem carrier_limit (hg : StrongLimit q G) (hd : 2 ≤ d)
    (hh : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0)
    {r : Matrix (Fin d) (Fin d) ℂ} (hr : rᴴ = r) (hr₀ : r ≠ 0) (hrt : trace r = 0)
    (J : JointRows hS r Q κ) : CarrierLimit J G := by
  have hg' := hg.of_charge hd hh h₀ ht hr hr₀ hrt
  exact ⟨time_cost hg' hd hr hr₀ hrt J,
    fun {_} _ => space_cost hg' hd hr hr₀ hrt J _,
    fun {_} _ => matrixEntry_limit hg' hd hr hr₀ hrt J _⟩

theorem basis_carrier_limit (hg : StrongLimit q G) (hd : 2 ≤ d)
    (hh : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) (j : Fin n)
    (J : JointRows hS (S.V.T j) Q κ) : CarrierLimit J G :=
  carrier_limit hg hd hh h₀ ht (S.V.herm j) (basis_charge S j).2 (S.V.trace_T j) J

end Kpz.Profile.Gauge.Shear
