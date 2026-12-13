module

public import Quench.Three.Line.Harmonic
public import Quench.Kubo.Line
public import Quench.Thermal.ScaleCriterion

/-!
# The finite and infinite spin spectra in absolute lattice units
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Magnetic

open Modular
open scoped Real

variable {w : ℕ → Weights} {u C a r θ t : ℝ} {j : ℕ} {z : ℂ}

open SpinTorus RowSpectrum Real Spectral
open scoped Classical

variable {M m l : ℕ} {f : Colour → ℝ}
local notation "Ω₀" => (ringVacuum Colour M)
local notation "X" => (Fin M → Colour)

open Window
local notation "x₀" => (2/15:ℝ)

variable {ι : Type*} {b : Filter ι} {N L : ι → ℕ} [∀ i, NeZero (N i)]
  {S : ∀ i, RowSpectrum Colour (N i)} {β p : ι → ℝ} {κ : ℝ}

/-- The normalization comes from the matrix element of the first exact
doublet of the thermal ring. The factor of inverse temperature converting
a spectral weight to a derivative is kept separate. -/
def units {m : ℕ} [NeZero m] (T : RowSpectrum Colour m) (f : Colour → ℝ) :=
  m * doubletWeight T f * calibration

theorem units_pos (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1)
    (hn : Tendsto N b atTop) (ho : ∀ i, (S i).Orthonormal) :
    ∀ᶠ i in b, 0 < units (S i) f := by
  filter_upwards [hn.eventually mass_eq_doublet,mass_pos hf hv hn ho] with i he hm
  rw [units,← he]
  exact mul_pos (mul_pos (Nat.cast_pos.mpr (NeZero.pos _)) hm) calibration_pos

theorem set_units (hn : Tendsto N b atTop) {g : ι → ℝ} {d : ℝ}
    (h : Tendsto (fun i => g i / N i / magneticMass (S i) f) b (𝓝 (calibration*d))) :
    Tendsto (fun i => g i / units (S i) f) b (𝓝 d) := by
  have hh := h.div_const calibration
  rw [mul_div_cancel_left₀ _ calibration_pos.ne'] at hh
  refine hh.congr' ?_
  filter_upwards [hn.eventually mass_eq_doublet] with i hi
  rw [units,hi]
  ring

theorem finite_reading (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1)
    (hn : Tendsto N b atTop) (ho : ∀ i, (S i).Orthonormal)
    (ht : ∀ᶠ i in b, |velocity ell*β i-N i| ≤ 1)
    (hl : Tendsto (fun i => (L i:ℝ)/N i) b atTop)
    (hp : Tendsto (fun i => p i * N i) b (𝓝 (2*π*κ)))
    (hP : ∀ᶠ i in b, ∃ j : ℤ, p i*L i = 2*π*j) (m : ℕ) :
    Tendsto (fun i => Thermal.reading (Kubo.spectrum (β i) (p i) f (L i)) m / units (S i) f)
      b (𝓝 (Thermal.harmonic (fun t => Thermal.profile x₀ (κ,t)) m)) := by
  have h := cut_harmonic hf hv hn ho ht hl hp (bulkEnergy Colour) m
  rw [Int.natAbs_natCast,Thermal.cylinder_profile (by norm_num) (by norm_num)] at h
  refine set_units hn (h.congr' ?_)
  filter_upwards [hP,(thermal_size hn ht).eventually (eventually_ge_atTop 0),
    hl.eventually (eventually_gt_atTop 0)] with i hi hβ hl'
  have hl₀ : 0 < (L i:ℝ) := (div_pos_iff_of_pos_right (by exact_mod_cast NeZero.pos (N i))).mp hl'
  let : NeZero (L i) := ⟨(Nat.cast_pos.mp hl₀).ne'⟩
  rw [Kubo.reading _ _ hi,cutSample,← Spatial.centre hβ _ _ hi]
  rfl

theorem infinite_reading (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1)
    (hn : Tendsto N b atTop) (ho : ∀ i, (S i).Orthonormal)
    (ht : ∀ᶠ i in b, |velocity ell*β i-N i| ≤ 1)
    (hp : Tendsto (fun i => p i * N i) b (𝓝 (2*π*κ))) (m : ℕ) :
    Tendsto (fun i => Thermal.reading (Kubo.lineSpectrum (β i) (p i) f) m / units (S i) f)
      b (𝓝 (Thermal.harmonic (fun t => Thermal.profile x₀ (κ,t)) m)) := by
  have h := line_harmonic hf hv hn ho ht hp (bulkEnergy Colour) m
  rw [Int.natAbs_natCast,Thermal.cylinder_profile (by norm_num) (by norm_num)] at h
  refine set_units hn (h.congr' ?_)
  filter_upwards [(thermal_size hn ht).eventually (eventually_ge_atTop 0)] with i hβ
  rw [Kubo.line_reading hβ hf (p i) m]

end Quench.Potts.Three.Magnetic
end
