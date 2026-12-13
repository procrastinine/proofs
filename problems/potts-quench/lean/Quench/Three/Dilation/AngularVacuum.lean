module

public import Quench.Three.Dilation.AngularAnnuli
public import Quench.Three.Vacuum.Wave

/-!
# The vacuum sector on every physical displacement

At positive real part the short arc is the exact spin two-point
function on the infinite cylinder. Its coefficient is the total
weight of the lowest charged doublet.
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

theorem chiral_phase (a : Label) (Z : ℂ) :
    modeAt a Z (conj Z) = (exp (-(Z.re*a.rate)) : ℝ) *
      Complex.exp (-(2*π*(Z.im:ℂ))*I*a.spin) := by
  have he : modeAt a Z (conj Z) =
      modeAt a ((Z.re:ℝ):ℂ) ((Z.re:ℝ):ℂ) * modeAt a (Z.im*I) (-(Z.im*I)) := by
    rw [← modeAt_add,Complex.re_add_im,← sub_eq_add_neg]
    congr 1
    apply Complex.ext <;> simp
  rw [he,modeAt_real,modeAt_space,neg_mul]

theorem sector_wave (w : Weights) (a b : Label) (Z : ℂ) :
    sectorTerm w a b Z * (exp (-((1+Z.re)*a.rate)) : ℝ) =
      (w (a,b):ℂ) * bareWave 1 Z.re (2*π*Z.im) (a,b) := by
  rw [sectorTerm,← map_neg,chiral_phase,chiral_phase,Complex.neg_re,Complex.neg_im,bareWave]
  simp only [Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_ofNat,
    Complex.ofReal_exp,← mul_assoc]
  rw [show ∀ A B C D E F : ℂ, A*B*C*D*E*F = A*(B*C*D*E*F) by intros;ring]
  simp only [mul_assoc,← Complex.exp_add]
  ring_nf

theorem sector_axis (w : Weights) (a : Label) (Z : ℂ) :
    sector w a Z * (exp (-((1+Z.re)*a.rate)) : ℝ) =
      ∑' b, (w (a,b):ℂ) * bareWave 1 Z.re (2*π*Z.im) (a,b) := by
  rw [sector,← tsum_mul_right]
  exact tsum_congr fun b => sector_wave w a b Z

theorem Realization.vacuum [∀ i, NeZero (N i)] {S : ∀ i, RowSpectrum Colour (N i)}
    {w : Weights} (h : Realization v S f w) (hZ : 0 < Z.re) :
    sector w (bottom 0) Z =
      ↑(w (origin,bottom 2) * Thermal.cylinder (2/15) (2*π*Z.re) (2*π*Z.im)) := by
  obtain ⟨W,rfl,hc⟩ := h.control
  have hh := hc.wave (by norm_num) (by norm_num) (show 0 < 2*π*Z.re by positivity) (2*π*Z.im)
  rw [mul_div_cancel_left₀ _ (by positivity),← sector_axis,origin_rate,
    show -((1+Z.re)*(-(2*π/15))) = (2*π+2*π*Z.re)/15 by ring] at hh
  exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (exp_pos _).ne') hh

theorem point_im (ρ φ : ℝ) : (point ρ φ).im = ρ * sin φ := by
  rw [point,Complex.im_ofReal_mul,cis,Complex.exp_ofReal_mul_I]
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add]

theorem cylinder_polar (φ ρ : ℝ) :
    2 * (cosh (2*π*(point ρ φ).re) - cos (2*π*(point ρ φ).im)) =
      4*(sinh (π*cos φ*ρ)^2 + sin (π*sin φ*ρ)^2) := by
  rw [point_re,point_im,show 2*π*(ρ*cos φ) = 2*(π*cos φ*ρ) by ring,
    show 2*π*(ρ*sin φ) = 2*(π*sin φ*ρ) by ring,cosh_two_mul,cos_two_mul]
  linarith only [cosh_sq_sub_sinh_sq (π*cos φ*ρ),sin_sq_add_cos_sq (π*sin φ*ρ)]

theorem cylinder_polar_limit (φ : ℝ) :
    Tendsto (fun ρ => ρ^η₀ * Thermal.cylinder x₀ (2*π*(point ρ φ).re) (2*π*(point ρ φ).im))
      (𝓝[>] (0:ℝ)) (𝓝 ((2*π)^(-η₀))) := by
  have h₁ : Tendsto (fun t : ℝ => t⁻¹ * sinh (π*cos φ*t)) (𝓝[≠] 0) (𝓝 (π*cos φ)) := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul (π*cos φ)).sinh.tendsto_slope_zero)
  have h₂ : Tendsto (fun t : ℝ => t⁻¹ * sin (π*sin φ*t)) (𝓝[≠] 0) (𝓝 (π*sin φ)) := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul (π*sin φ)).sin.tendsto_slope_zero)
  have h₃ := ((h₁.pow 2).add (h₂.pow 2)).const_mul 4
  rw [show 4*((π*cos φ)^2+(π*sin φ)^2) = (2*π)^2 from by
    linear_combination 4*π^2*(sin_sq_add_cos_sq φ)] at h₃
  have hc : ContinuousAt (fun y : ℝ => y ^ (-x₀)) ((2*π)^2) :=
    continuousAt_id.rpow_const (.inl (by positivity : (2*π)^2 ≠ 0))
  have h₄ := hc.tendsto.comp (h₃.mono_left (nhdsGT_le_nhdsNE 0))
  rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ 2*π),
    show ((2:ℕ):ℝ)*(-x₀) = -η₀ by norm_num] at h₄
  refine h₄.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hr
  have hp : 0 < ρ := hr
  rw [Function.comp_apply,Thermal.cylinder,cylinder_polar,mul_pow,mul_pow,← mul_add,
    mul_left_comm,Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul (by positivity : 0 ≤ ρ⁻¹),
    show ((2:ℕ):ℝ)*(-x₀) = -η₀ by norm_num,Real.inv_rpow hp.le,Real.rpow_neg hp.le,inv_inv]

variable {w : Weights}

theorem Realization.average_vacuum [∀ i, NeZero (N i)] {S : ∀ i, RowSpectrum Colour (N i)}
    (h : Realization v S f w) :
    Tendsto (fun ρ => averaged w ρ (bottom 0)) (𝓝[>] 0)
      (𝓝 ((π * (w (origin,bottom 2)*(2*π)^(-η₀)) : ℝ):ℂ)) := by
  let L := w (origin,bottom 2)*(2*π)^(-η₀)
  have he : (↑(π * (w (origin,bottom 2)*(2*π)^(-η₀)) : ℝ):ℂ) =
      ∫ _φ in angles, (L:ℂ) := by
    rw [setIntegral_const,angles,volume_real_Ioo,show π/2- -(π/2) = π by ring,
      max_eq_left pi_pos.le,Complex.real_smul,Complex.ofReal_mul]
  obtain ⟨C,_,hc⟩ := sector_growth h.centered h.unit one_pos
  rw [he]
  unfold averaged
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun ρ => (scaled_measurable _ _ _).aestronglyMeasurable) ?_
    (majorant_integrable.const_mul (C*exp (1*(bottom 0).rate))) ?_
  · filter_upwards [Ioc_mem_nhdsGT (show 0 < min 1 ((1:ℝ)/4) by positivity)] with ρ hr
    exact (ae_restrict_mem measurableSet_Ioo).mono fun φ hφ => hc h hr _ φ hφ
  filter_upwards [ae_restrict_mem (s := angles) measurableSet_Ioo] with φ hφ
  have ht := (cylinder_polar_limit φ).const_mul (w (origin,bottom 2))
  refine ((Complex.continuous_ofReal.tendsto L).comp ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hr
  have hz : 0 < (point ρ φ).re := by
    rw [point_re];exact mul_pos hr (cos_pos hφ)
  simp only [Function.comp_apply,scaledSector,h.vacuum hz,Complex.ofReal_mul]
  ring

theorem radius_small (hp : 0 < P) :
    Tendsto (fun δ : ℝ => δ/P) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [zero_div,id_eq] using ((continuous_id.tendsto (0:ℝ)).div_const P).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin] with δ hd
  exact div_pos hd hp

theorem AngularLimit.vacuum {u : Ultrafilter ℝ} {a : ℝ} {A : Label → ℂ}
    (h : AngularLimit u w a r A) (hu : (u : Filter ℝ) ≤ 𝓝[>] 0) (hw : Admits v N f r w a) :
    A (bottom 0) = ↑((exp r)^η₀*(a*w (origin,bottom 2))*(π*(2*π)^(-η₀))) := by
  obtain ⟨M,hM,S,hs⟩ := hw
  have ht := hs.toRealization.average_vacuum.comp (radius_small (exp_pos r))
  refine (tendsto_nhds_unique (h _) ((ht.const_mul (↑(exp r^η₀*a:ℝ):ℂ)).mono_left hu)).trans ?_
  rw [← Complex.ofReal_mul]
  congr 1
  ring

end Quench.Potts.Three.Magnetic.Dilation
