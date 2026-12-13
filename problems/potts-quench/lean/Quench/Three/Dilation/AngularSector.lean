module

public import Quench.Three.Dilation.AngularMeasure

/-!
# One exterior level of the angular trace

On the physical slice the sum of absolute values at a fixed exterior
level is controlled by the two-arc heat kernel. For sufficiently
small marks this gives arbitrarily slow exponential growth in the
exterior energy, uniformly in the circumference sequence.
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

def sectorTerm (w : Weights) (a b : Label) (Z : ℂ) :=
  (w (a,b):ℂ) * (modeAt a (-Z) (-conj Z) * modeAt b Z (conj Z))

def sector (w : Weights) (a : Label) (Z : ℂ) := ∑' b, sectorTerm w a b Z

def scaledSector (w : Weights) (ρ : ℝ) (a : Label) (φ : ℝ) :=
  ((ρ^η₀:ℝ):ℂ) * sector w a (point ρ φ)

def averaged (w : Weights) (ρ : ℝ) (a : Label) :=
  ∫ φ in angles, scaledSector w ρ a φ

theorem modeAt_slice (a : Label) (Z : ℂ) :
    ‖modeAt a Z (conj Z)‖ = exp (-Z.re*a.rate) := by
  rw [modeAt_norm,Complex.conj_re,a.energy]
  ring_nf

theorem sector_measurable (w : Weights) (a : Label) (ρ : ℝ) :
    Measurable (fun φ => sector w a (point ρ φ)) := by
  apply Measurable.tsum
  intro b
  exact (show Continuous (fun φ => sectorTerm w a b (point ρ φ))
    by unfold sectorTerm modeAt Modular.turn point cis;fun_prop).measurable

theorem scaled_measurable (w : Weights) (a : Label) (ρ : ℝ) :
    Measurable (scaledSector w ρ a) :=
  measurable_const.mul (sector_measurable _ _ _)

variable [∀ i, NeZero (N i)] {S : ∀ i, RowSpectrum Colour (N i)} {w : Weights}

theorem Realization.sector_norm (h : Realization v S f w) (a b : Label) (Z : ℂ) (x : ℝ) :
    ‖sectorTerm w a b Z‖ = density w x Z.re (a,b) * exp ((x+Z.re)*a.rate) := by
  rw [sectorTerm,norm_mul,Complex.norm_of_nonneg (h.nonneg _),norm_mul,
    ← map_neg,modeAt_slice,modeAt_slice,Complex.neg_re,neg_neg,density]
  simp only [← mul_assoc]
  simp only [mul_assoc,← exp_add]
  ring_nf

private theorem density_nn (h : Realization v S f w) (x y : ℝ) (p : Label × Label) :
    0 ≤ density w x y p :=
  mul_nonneg (h.nonneg _) (mul_nonneg (exp_pos _).le (exp_pos _).le)

theorem Realization.sector_summable (h : Realization v S f w) (a : Label) (hZ : 0 < Z.re) :
    Summable (fun b => sectorTerm w a b Z) := by
  have hs := (h.summable one_pos hZ).comp_injective (Prod.mk_right_injective a)
  exact (hs.mul_right (exp ((1+Z.re)*a.rate))).of_norm_bounded
    (fun b => (h.sector_norm a b Z 1).le)

theorem Realization.sector_bound (h : Realization v S f w) (a : Label)
    (hx : 0 < x) (hZ : 0 < Z.re) :
    ‖sector w a Z‖ ≤ heat w x Z.re * exp ((x+Z.re)*a.rate) := by
  refine (norm_tsum_le_tsum_norm (h.sector_summable a hZ).norm).trans ?_
  simp_rw [h.sector_norm a _ _ x]
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right
    (((h.summable hx hZ).comp_injective (Prod.mk_right_injective a)).tsum_le_tsum_of_inj
      (Prod.mk a) (Prod.mk_right_injective _) (fun p _ => density_nn h x Z.re p)
      (fun _ => le_rfl) (h.summable hx hZ)) (exp_pos _).le

theorem sector_growth (hf : ∑ i, f i = 0) (hv : spinVariance f = 1)
    (hx : 0 < x) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} {v : Ultrafilter ι} {N : ι → ℕ} [∀ i, NeZero (N i)]
      {S : ∀ i, RowSpectrum Colour (N i)} {w : Weights}, Realization v S f w →
      ∀ {ρ : ℝ}, ρ ∈ Set.Ioc 0 (min 1 (x/4)) → ∀ a : Label, ∀ φ ∈ angles,
        ‖scaledSector w ρ a φ‖ ≤ C * exp (x*a.rate) * majorant φ := by
  obtain ⟨C,hC,h⟩ := sharp hf hv (half_pos hx)
  refine ⟨C*exp (x*(2*π/15)),by positivity,?_⟩
  intro ι v N hn S w hw ρ hr a φ hφ
  have hz : 0 < ρ := hr.1
  have hc : 0 < cos φ := cos_pos hφ
  have hu : (point ρ φ).re ∈ Set.Ioc 0 (min 1 (x/2/2)) := by
    rw [point_re,show x/2/2 = x/4 by ring]
    exact ⟨mul_pos hz hc,(mul_le_of_le_one_right hz.le (cos_le_one _)).trans hr.2⟩
  have he : exp ((x/2+(point ρ φ).re)*a.rate) ≤ exp (x*(2*π/15)) * exp (x*a.rate) := by
    rw [← exp_add,exp_le_exp]
    have he' := hu.2.trans (min_le_right _ _)
    have hb : 0 ≤ x-(x/2+(point ρ φ).re) := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left (rate_floor a) hb,
      mul_pos pi_pos (add_pos (half_pos hx) hu.1)]
  rw [scaledSector,norm_mul,Complex.norm_of_nonneg (rpow_nonneg hz.le _)]
  refine (mul_le_mul_of_nonneg_left
    ((hw.sector_bound a (half_pos hx) hu.1).trans (mul_le_mul (h hw hu) he
      (exp_pos _).le (mul_nonneg hC.le (rpow_nonneg hu.1.le _))))
    (rpow_nonneg hz.le η₀)).trans_eq ?_
  rw [point_re,Real.mul_rpow hz.le hc.le,Real.rpow_neg hz.le]
  have hh := mul_inv_cancel₀ (rpow_pos_of_pos hz η₀).ne'
  unfold majorant
  linear_combination (norm := ring) (C*cos φ^(-η₀)*exp (x*(2*π/15))*exp (x*a.rate))*hh

end Quench.Potts.Three.Magnetic.Dilation
