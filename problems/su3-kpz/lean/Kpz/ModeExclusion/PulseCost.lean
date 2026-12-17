import Kpz.ModeExclusion.PulseBalance
import Kpz.ModeExclusion.PulseTrim

/-!
# Cost of removing the spatial ramp

The row action preserves the Hilbert norm and the observation norm is
bounded by it. Hence the price of changing the tested input is at most
twice its Hilbert distance.
-/
noncomputable section
open Filter Topology MeasureTheory Real Set
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell Kpz.LaxFamily
open scoped NNReal ENNReal

namespace Kpz.ModeExclusion.Quantum

variable {d n k m : ℕ} {S : Kpz.LaxFamily.Setting n d}
    {N b v ε δ C H B t s : ℝ} {c : Cutoff} {J : ℕ}

open Kpz.ModeExclusion.Poisson Kpz.Fibre
open RectangleModule Kpz.Rows Kpz.Setting
set_option maxRecDepth 4096
variable [NeZero d] [NeZero (d-1)] {hS : IsDefiningSU S}
  {a b₀ : ℕ} {hb : UniformBounds c d B} {hs : 4 < s}

open Microscopic

lemma transform_integrable (hS : IsDefiningSU S) (hb : UniformBounds c d B)
    (hs : 4 < s) (N t : ℝ) (Y : Hs d) :
    let ρ := spinLaw d hb.one s t
    Integrable (fun p => ‖observe d ((ensemble hS c hs N t).transform (rows p.1 p.2) Y - Y)‖)
      (sampleLaw ρ.mass ρ.normalize) := by
  intro ρ
  let F := ensemble hS c hs N t
  have hm : F.MeasurableFields := spinWord_measurable hS c (by positivity) N t
  have h₁ : Measurable (fun p : Sample (Cell.Mark d) =>
      ‖observe d (F.transform (rows p.1 p.2) Y - Y)‖) := by
    refine measurable_from_prod_countable_right fun j => ?_
    exact ((observe d).continuous.comp_stronglyMeasurable
      ((hm.action Y j).sub stronglyMeasurable_const)).norm.measurable
  refine (integrable_const (‖Y‖+‖Y‖)).mono' h₁.aestronglyMeasurable (.of_forall fun p => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  refine (observe_norm _).trans ((norm_sub_le _ _).trans ?_)
  rw [(F.valid_word _).regular.norm_eq]

lemma displacement_smul (hS : IsDefiningSU S) (hb : UniformBounds c d B)
    (hs : 4 < s) (N t : ℝ) (z : ℂ) (Y : Hs d) :
    displacement hS hb hs N t (z • Y) = ‖z‖ * displacement hS hb hs N t Y := by
  simp only [displacement,map_smul,←smul_sub,norm_smul,integral_const_mul]

lemma displacement_shift (hS : IsDefiningSU S) (hb : UniformBounds c d B)
    (hs : 4 < s) (N t : ℝ) (Z Y : Hs d) :
    displacement hS hb hs N t Y ≤ displacement hS hb hs N t Z + 2*‖Z-Y‖ := by
  let ρ := spinLaw d hb.one s t
  let μ := sampleLaw ρ.mass (ρ.normalize : Measure (Cell.Mark d))
  let F := ensemble hS c hs N t
  have h₁ : (∫ _p : Sample (Cell.Mark d), 2*‖Z-Y‖ ∂μ) = 2*‖Z-Y‖ := by simp [μ]
  unfold displacement
  rw [←h₁,←integral_add (transform_integrable hS hb hs N t Z) (integrable_const _)]
  refine integral_mono (transform_integrable hS hb hs N t Y)
    ((transform_integrable hS hb hs N t Z).add (integrable_const _)) fun p => ?_
  let l := rows p.1 p.2
  have h₂ := norm_sub_le (F.transform l (Z-Y)) (Z-Y)
  rw [(F.valid_word l).regular.norm_eq,←two_mul] at h₂
  have h₃ := (observe_norm _).trans h₂
  rw [show F.transform l (Z-Y) - (Z-Y) =
    (F.transform l Z-Z) - (F.transform l Y-Y) by rw [map_sub]; abel,map_sub] at h₃
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans
    ((abs_norm_sub_norm_le _ _).trans (by rwa [norm_sub_rev])))

lemma witness_cost (ha₁ : 1 ≤ a) (ha : a < d)
    {L M : ℕ} (hk : 1 ≤ k) (hm : k ≤ m)
    (hr : 0 ≤ δ) (he : 2*(m:ℝ) ≤ δ^2*((M*L^2:ℕ):ℝ)) :
    displacement hS hb hs L t (witness hS ha₁ ha L M) ≤
      (√M)⁻¹*2*displacement hS hb hs L t
        (ramp hS (exteriorRectangle ha.le (2*L-a)) ha₁ ha k m (M*L^2)) +
      4*δ*‖witness hS ha₁ ha L M‖ := by
  let R := exteriorRectangle ha.le (2*L-a)
  have e := ramp_close hS R ha₁ ha hk hm hr he
  have h := displacement_shift hS hb hs L t (Z:=(2:ℂ) • ramp hS R ha₁ ha k m (M*L^2))
      (Y:=mark hS R ha₁ ha 0 (M*L^2))
  rw [displacement_smul,Complex.norm_ofNat] at h
  rw [witness,displacement_smul,norm_smul,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
  have h' := h.trans (add_le_add_right (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 2)) _)
  refine (mul_le_mul_of_nonneg_left h' (by positivity)).trans_eq ?_
  dsimp only [R]
  ring

end Kpz.ModeExclusion.Quantum
