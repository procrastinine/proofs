module

public import Quench.Three.Dilation.TiltAngles

/-!
# Integration over the angular half-circle

The point where the orientation changes splits a rotated half-circle
into two intervals. These cover the target interval except for one
point. The singularity at its endpoints is integrable because the
spin exponent is less than one.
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

def majorant (φ : ℝ) := (cos φ)^(-η₀)

theorem majorant_pos (hφ : φ ∈ angles) : 0 < majorant φ :=
  rpow_pos_of_pos (cos_pos hφ) _

theorem majorant_integrable : IntegrableOn majorant angles := by
  have h₁ := (intervalIntegral.intervalIntegrable_rpow' (a := π) (b := 0)
    (by norm_num : -1 < -η₀)).comp_sub_left (π/2)
  have h₂ := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := π)
    (by norm_num : -1 < -η₀)).comp_add_right (π/2)
  rw [show π/2-π = -(π/2) by ring,sub_zero] at h₁
  rw [zero_sub,show π-π/2 = π/2 by ring] at h₂
  have ht := (h₁.add h₂).const_mul ((2/π)^(-η₀))
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [pi_pos])] at ht
  refine Integrable.mono' ht ((continuous_cos.measurable.pow measurable_const).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with φ hφ
  have hh := abs_lt.mpr hφ
  have hx : 0 < π/2-|φ| := sub_pos.mpr hh
  have hc : 2/π * (π/2-|φ|) ≤ cos φ := by
    simpa only [sin_pi_div_two_sub,cos_abs] using
      mul_le_sin hx.le (sub_le_self (π/2) (abs_nonneg φ))
  rw [Real.norm_of_nonneg (majorant_pos hφ).le]
  refine (rpow_le_rpow_of_nonpos (by positivity) hc (show -η₀ ≤ 0 by norm_num)).trans ?_
  rw [Real.mul_rpow (by positivity) hx.le]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total 0 φ with h|h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (rpow_nonneg (by positivity) _)
  rw [abs_of_nonpos h,sub_neg_eq_add,add_comm (π/2) φ]
  exact le_add_of_nonneg_left (rpow_nonneg (by linarith [hφ.2]) _)

variable {F G : ℝ → ℂ}

theorem angle_split (ht : θ ∈ angles) (hf : IntegrableOn F angles) :
    (∫ φ in angles, F φ) = (∫ φ in Set.Ioo (-(π/2)) θ, F φ) +
      ∫ φ in Set.Ioo θ (π/2), F φ := by
  have h₁ := (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mpr
    (hf.mono_set (Set.Ioo_subset_Ioo le_rfl ht.2.le))
  have h₂ := (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.2.le).mpr
    (hf.mono_set (Set.Ioo_subset_Ioo ht.1.le le_rfl))
  have he := intervalIntegral.integral_add_adjacent_intervals h₁ h₂
  rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.2.le,
    intervalIntegral.integral_of_le (ht.1.trans ht.2).le,integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at he
  exact he.symm

private theorem translate_interval {a b d : ℝ} (hab : a ≤ b)
    (he : ∀ x ∈ Set.Ioo a b, F x = G (x+d)) :
    (∫ x in Set.Ioo a b, F x) = ∫ y in Set.Ioo (a+d) (b+d), G y := by
  rw [setIntegral_congr_fun measurableSet_Ioo (g := fun x => G (x+d)) (fun _ hx => he _ hx),
    ← integral_Ioc_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_of_le (add_le_add_left hab d)]

theorem angle_exchange (ht : θ ∈ angles) (hf : IntegrableOn F angles) (hg : IntegrableOn G angles)
    (he : ∀ φ ∈ angles, φ ≠ θ → F φ = G (shifted θ φ)) :
    (∫ φ in angles, F φ) = ∫ φ in angles, G φ := by
  have ht' : -θ ∈ angles := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  rw [angle_split ht hf,angle_split ht' hg,add_comm]
  congr 1
  · have hh := translate_interval (F := F) (G := G) (d := -θ-π/2) ht.2.le
      (fun φ hφ => by
        rw [he φ ⟨ht.1.trans hφ.1,hφ.2⟩ hφ.1.ne',shifted,ite_eq_left hφ.1]
        congr 1;ring)
    rwa [show θ+(-θ-π/2) = -(π/2) by ring, show π/2+(-θ-π/2) = -θ by ring] at hh
  have hh := translate_interval (F := F) (G := G) (d := -θ+π/2) ht.1.le
    (fun φ hφ => by
      rw [he φ ⟨hφ.1,hφ.2.trans ht.2⟩ hφ.2.ne,shifted,ite_eq_right (not_lt_of_ge hφ.2.le)]
      congr 1;ring)
  rwa [show -(π/2)+(-θ+π/2) = -θ by ring, show θ+(-θ+π/2) = π/2 by ring] at hh

end Quench.Potts.Three.Magnetic.Dilation
