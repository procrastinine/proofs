module

public import Quench.Kubo.Probe
public import Quench.Kubo.Spectrum

/-!
# The finite-ring fluctuation and response identities

A single positive measure gives the equilibrium Fourier coefficients
and the real-time derivative of the released state. This result applies
to every ring size and every colour count, including momentum zero.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n : ℕ} {p β t τ : ℝ} {f : C → ℝ}

local notation "X" => (Fin n → C)

open Real MeasureTheory
variable [NeZero n] {S : RowSpectrum C n}

theorem transition_integral (u β t a : ℝ) (m : ℕ) :
    (∫ s in (0:ℝ)..1, cos ((2*π*m)*s) * (u * cos (a*(β*t/(2*π))) * exp ((β*a)*s))) =
      u * mass (β*a) * (Thermal.kernel m (β*a/(2*π)) * cos (β*a/(2*π)*t)) := by
  have h (s : ℝ) :
      cos ((2*π*m)*s) * (u * cos (a*(β*t/(2*π))) * exp ((β*a)*s)) =
        (u * cos (β*a/(2*π)*t)) * (cos ((2*π*m)*s) * exp ((β*a)*s)) := by
    rw [show a*(β*t/(2*π)) = β*a/(2*π)*t by ring]
    ring
  simp only [h,intervalIntegral.integral_const_mul,mass_harmonic]
  ring

theorem mixed (h : S.Orthonormal) (hp : ∃ l : ℤ, p*n = 2*π*l) (β : ℝ) (f : C → ℝ)
    (m : ℕ) (T : ℝ) :
    (∫ s in (0:ℝ)..1, cos ((2*π*m)*s) * pair β p (β*T/(2*π)) f n s) =
      ∫ E, Thermal.kernel m E * cos (E*T) ∂(atomic S β p f : Measure ℝ) := by
  rw [atomic_integral]
  simp only [pair_expansion h hp,Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum]
    · exact sum_congr rfl fun j _ => transition_integral _ _ _ _ _
    intro j _
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  intro i _
  exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- The equilibrium Fourier coefficient equals the response spectrum
tested by the thermal kernel. The zero coefficient is its total mass. -/
theorem reading (β : ℝ) (f : C → ℝ) (hp : ∃ l : ℤ, p*n = 2*π*l) (m : ℕ) :
    Thermal.reading (spectrum β p f n) m =
      ∑ j : Fin n, cos (p*j.val) * (Spatial.timeMode (bulkEnergy C) β f m j.val n).re := by
  have h := mixed (basis_orthonormal C n) hp β f m 0
  rw [spectrum_eq,Thermal.reading,← pair_harmonic]
  simpa only [mul_zero,zero_div,cos_zero,mul_one] using h.symm

theorem response (β : ℝ) (f : C → ℝ) (hp : ∃ l : ℤ, p*n = 2*π*l) (T : ℝ) :
    (∫ s in (0:ℝ)..1, pair β p (β*T/(2*π)) f n s) =
      Thermal.cosine (spectrum β p f n) T := by
  have h := mixed (basis_orthonormal C n) hp β f 0 T
  rw [spectrum_eq,Thermal.cosine]
  simpa only [Nat.cast_zero,mul_zero,zero_mul,cos_zero,one_mul,Thermal.kernel,ite_true] using h

/-- At physical time βT/(2π), the derivative with respect to the
preparation field is β times the cosine transform. -/
theorem derivative (β : ℝ) (hf : ∑ i, f i = 0) (hp : ∃ l : ℤ, p*n = 2*π*l) (T : ℝ) :
    HasDerivAt (release β p (β*T/(2*π)) f n)
      (β * Thermal.cosine (spectrum β p f n) T) 0 := by
  rw [← response β f hp T]
  exact release_deriv _ _ _ hf

end Quench.Potts.Kubo
end
