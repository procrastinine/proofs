module

public import Quench.Three.Charge.Leading

/-!
# Comparing the two leading radial coefficients

One may choose a basis adapted to the colour cycle at each
logarithmic scale. Uniqueness of the annular coefficients then
removes this choice.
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

variable {u : Ultrafilter ℝ} {a : ℝ} {w : Weights} {A : Label → ℂ}

theorem averaged_lower [∀ i, NeZero (M i)] {R : ∀ i, CycleBasis (M i)}
    (hr : Realization v (fun i => (R i).toRowSpectrum) f w)
    (hρ : ρ ∈ Set.Ioc 0 (min 1 (1/4))) :
    2 * (averaged w ρ (bottom 0)).re ≤ (averaged w ρ (bottom 2)).re := by
  obtain ⟨C,_,hc⟩ := sector_growth hr.centered hr.unit one_pos
  have h (j : Label) : IntegrableOn (scaledSector w ρ j) angles := by
    refine (majorant_integrable.const_mul (C * exp (1*j.rate))).mono'
      (scaled_measurable _ _ _).aestronglyMeasurable ?_
    exact (ae_restrict_mem measurableSet_Ioo).mono fun φ hφ => hc hr hρ j φ hφ
  unfold averaged
  have re (j : Label) : (∫ φ in angles, scaledSector w ρ j φ).re =
      ∫ φ in angles, (scaledSector w ρ j φ).re := (integral_re (h j)).symm
  rw [re,re,← integral_const_mul]
  refine integral_mono_ae ((h _).re.const_mul _) (h _).re ?_
  filter_upwards [ae_restrict_mem (s := angles) measurableSet_Ioo] with φ hφ
  have hz : 0 < (point ρ φ).re := by rw [point_re];exact mul_pos hρ.1 (cos_pos hφ)
  have hi : |(point ρ φ).im| < 1 := by
    rw [point_im,abs_mul,abs_of_pos hρ.1]
    exact (mul_le_of_le_one_right hρ.1.le (abs_sin_le_one _)).trans_lt
      ((hρ.2.trans (min_le_right _ _)).trans_lt (by norm_num))
  simp only [scaledSector,Complex.re_ofReal_mul]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (charge_lower hr hz hi) (Real.rpow_nonneg hρ.1.le _)

theorem AngularLimit.charged [∀ i, NeZero (M i)] {R : ∀ i, CycleBasis (M i)}
    (h : AngularLimit u w a r A) (hu : (u : Filter ℝ) ≤ 𝓝[>] 0)
    (hs : Scale v N (fun i => (R i).toRowSpectrum) f r w a) :
    2*(A (bottom 0)).re ≤ (A (bottom 2)).re := by
  refine le_of_tendsto_of_tendsto (((Complex.continuous_re.tendsto _).comp (h _)).const_mul 2)
    ((Complex.continuous_re.tendsto _).comp (h _)) ?_
  have ht := (radius_small (exp_pos r)).mono_left hu
  filter_upwards [ht.eventually (Ioc_mem_nhdsGT
    (show 0 < min 1 ((1:ℝ)/4) by positivity))] with δ hδ
  simp only [Function.comp_apply,punctured,Complex.re_ofReal_mul]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (averaged_lower hs.toRealization hδ)
    (mul_nonneg (Real.rpow_nonneg (exp_pos _).le _) hs.nonnegative)

theorem annular_constant (hf : ∑ i, f i = 0) (hv : spinVariance f = 1)
    (hn : Tendsto N v atTop) (hu : (u : Filter ℝ) ≤ 𝓝[>] 0)
    (H : Annuli) (hl : ∀ {r w a}, Admits v N f r w a → AngularLimit u w a r (H.A r))
    (t : ℝ) : H.A t (bottom 0) = H.A 0 (bottom 0) := by
  apply H.constant
  intro s
  obtain ⟨M,hM,S,_,_,ht⟩ := select_scale hf hv hn s
  let R i := Classical.choice (cycle_basis (M i))
  obtain ⟨w,a,hs⟩ := scale_exists hf hv hn ht.aspect (S := fun i => (R i).toRowSpectrum)
    (fun i => (R i).unit)
  have ha : Admits v N f s w a := ⟨M,hM,_,hs⟩
  have hb := hl ha
  have hp : 0 ≤ (H.A s (bottom 0)).re := by
    rw [hb.vacuum hu ha,Complex.ofReal_re]
    have hp := hs.nonnegative
    have hn := hs.nonneg (origin,bottom 2)
    positivity
  exact ⟨hb.real _,hb.real _,hp,(le_mul_of_one_le_left hp (by norm_num : (1:ℝ) ≤ 2)).trans
    (hb.charged hu hs)⟩

end Quench.Potts.Three.Magnetic.Dilation
