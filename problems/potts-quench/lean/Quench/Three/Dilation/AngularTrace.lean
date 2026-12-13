module

public import Quench.Three.Dilation.AngularSector

/-!
# Interchanging the angular integral and the exterior trace

The normalization uses the displacement as a fraction of the spatial
period. Bounds on the short-arc trace justify integration without an
angular cutoff, including arbitrarily small chiral time gaps.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic.Dilation

open Filter Topology Real SpinTorus FK Spectral RowSpectrum
open Quench.Potts.Three.Modular
open Contact (Ratio)

local notation "γ₀" => (26/25:ℝ)
local notation "ζ₀" => (9/10:ℝ)
local notation "η₀" => (4/15:ℝ)
local notation "x₀" => (2/15:ℝ)

variable {f : Colour → ℝ} {d x y z b c r B K : ℝ}
  {ι : Type} {l : Filter ι} {v : Ultrafilter ι} {N J M T U : ι → ℕ}

open Complex (I)
open scoped ComplexConjugate
open Quench.Thermal.Corner (cis cis_add cis_re cis_norm)

variable {P Q δ ρ θ φ : ℝ} {Z : ℂ}

open MeasureTheory

def shortPair (w : Weights) (P : ℝ) (Z : ℂ) (δ φ : ℝ) :=
  (((δ/P)^η₀:ℝ):ℂ) * radial w P Z δ φ

variable [∀ i, NeZero (N i)] {S : ∀ i, RowSpectrum Colour (N i)} {w : Weights}
  (h : Realization v S f w)

include h

theorem Realization.radial_series
    (hr : δ/P ∈ Set.Ioo 0 Z.re) (hφ : φ ∈ angles) :
    shortPair w P Z δ φ = ∑' a, scaledSector w (δ/P) a φ * modeAt a Z (conj Z) := by
  have hp : (point (δ/P) φ).re ∈ Set.Ioo 0 Z.re := by
    rw [point_re]
    exact ⟨mul_pos hr.1 (cos_pos hφ),(mul_le_of_le_one_right hr.1.le (cos_le_one _)).trans_lt
      hr.2⟩
  have hd : 0 < (Z-point (δ/P) φ).re := by rw [Complex.sub_re]; exact sub_pos.mpr hp.2
  have hh := h.pair_summable hd
    (D := point (δ/P) φ) (W := conj Z) (E := conj (point (δ/P) φ))
    (by rw [← map_sub];simpa using hd) hp.1 (by simpa using hp.1)
  rw [shortPair,radial,pairAt,hh.tsum_prod,← tsum_mul_left]
  refine tsum_congr fun a => ?_
  rw [scaledSector,sector,← tsum_mul_left,← tsum_mul_left,← tsum_mul_right]
  refine tsum_congr fun b => ?_
  rw [sectorTerm,pairMode,modeAt_sub]
  ring

theorem Realization.radial_sum (hZ : 0 < Z.re)
    (hr : δ/P ∈ Set.Ioc 0 (min 1 (Z.re/2/4))) :
    IntegrableOn (shortPair w P Z δ) angles ∧
    (∫ φ in angles, shortPair w P Z δ φ) = traceOf (averaged w (δ/P)) Z (conj Z) := by
  let x := Z.re/2
  have hx := half_pos hZ
  obtain ⟨C,hC,hb⟩ := sector_growth h.centered h.unit hx
  let V (a : Label) := C * exp (-x*a.rate)
  let F (a : Label) (φ : ℝ) := scaledSector w (δ/P) a φ * modeAt a Z (conj Z)
  have hf (a : Label) : Measurable (F a) := (scaled_measurable w a _).mul measurable_const
  have hv : Summable V := (label_summable hx).mul_left C
  have hg : Integrable (fun φ => ∑' a, V a * majorant φ) (volume.restrict angles) := by
    simp_rw [tsum_mul_right]
    exact majorant_integrable.const_mul _
  have hd (a : Label) {φ : ℝ} (hφ : φ ∈ angles) : ‖F a φ‖ ≤ V a * majorant φ := by
    unfold F
    rw [norm_mul,modeAt_slice]
    refine (mul_le_mul_of_nonneg_right (hb h hr a φ hφ) (exp_pos _).le).trans_eq ?_
    unfold V x
    rw [mul_right_comm _ (majorant φ),mul_assoc C,← exp_add]
    ring_nf
  have hs {φ : ℝ} (hφ : φ ∈ angles) :
      HasSum (fun a => F a φ) (shortPair w P Z δ φ) := by
    have hr' : δ/P ∈ Set.Ioo 0 Z.re :=
      ⟨hr.1,lt_of_le_of_lt (hr.2.trans (min_le_right _ _)) (by linarith)⟩
    rw [h.radial_series hr' hφ]
    exact ((hv.mul_right _).of_norm_bounded (fun a => hd a hφ)).hasSum
  have ha : ∀ᵐ φ ∂volume.restrict angles, φ ∈ angles := ae_restrict_mem measurableSet_Ioo
  constructor
  · have hm := (Measurable.tsum (L := .unconditional Label) hf).aestronglyMeasurable
      (μ := volume.restrict angles)
    refine Integrable.mono' hg (hm.congr (ha.mono fun φ hφ => (hs hφ).tsum_eq)) ?_
    filter_upwards [ha] with φ hφ
    rw [← (hs hφ).tsum_eq]
    exact (norm_tsum_le_tsum_norm (hs hφ).summable.norm).trans
      ((hs hφ).summable.norm.tsum_le_tsum (fun a => hd a hφ) (hv.mul_right _))
  have hh := hasSum_integral_of_dominated_convergence (F := F)
    (f := shortPair w P Z δ) (fun a φ => V a*majorant φ)
    (fun a => (hf a).aestronglyMeasurable) (fun a => ha.mono fun _ hφ => hd a hφ)
    (.of_forall fun _ => hv.mul_right _) hg (ha.mono fun _ hφ => hs hφ)
  rw [← hh.tsum_eq,traceOf]
  refine tsum_congr fun a => ?_
  rw [averaged,← integral_mul_const]

end Quench.Potts.Three.Magnetic.Dilation
