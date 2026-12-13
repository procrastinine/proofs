module

public import Quench.Three.Spin.TiltResidual
public import Quench.Three.Dilation.Contact

/-!
# Vanishing trace errors after magnetic normalization

Both arcs have positive limiting aspect ratios. Their complementary
traces are uniformly bounded, while the lower bound on the spin
average loses at most one power of the circumference.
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

variable {w : ℝ} {W : Weights} [∀ i, NeZero (N i)] {S : ∀ i, RowSpectrum Colour (N i)}

omit [∀ i, NeZero (N i)] in
private theorem shortened (h : Ratio l T N x) (hn : Tendsto N l atTop) (hx : 0 < x)
    (hB : x < B) :
    ∀ᶠ i in l, (T i:ℝ) ≤ B*N i ∧ 4 * Contact.width (x/8) (N i) ≤ T i := by
  have ht := Contact.width_ratio hn (show 0 < x/8 by positivity)
  have hs : Ratio l (fun i => 4 * Contact.width (x/8) (N i)) N (4*(x/8)) := by
    unfold Ratio at *
    refine (ht.const_mul 4).congr fun i => ?_
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]
  filter_upwards [hn.eventually (eventually_gt_atTop 0),
    Tendsto.eventually h (gt_mem_nhds hB),hs.compare h (by linarith)] with i hi h₁ h₂
  exact ⟨(div_le_iff₀ (by positivity)).mp h₁.le,h₂.le⟩

variable (h : Realization v S f W)
include h

private theorem Realization.arc_error (H : TorusBound Colour normalization) (hw : |w| ≤ H.height)
    (ht : Ratio v T N x) (hx : 0 < x) (hu : Ratio v U N y) (hy : 0 < y) (B : ℝ) (hB : 0 ≤ B) :
    Tendsto (fun i => (B * exp (-(T i:ℝ)/4)) *
      (rectangleTrace Colour normalization (N i) (U i) (obliquePoint w) *
        (q Colour / ceiling f γ₀ (N i)))) v (𝓝 0) := by
  obtain ⟨K,hK,hk⟩ := H.tilt_any_upper calibrated hw h.large (ratio_large h.large hu hy) hy hu
  obtain ⟨c,hc,hl⟩ := spin_lower h.centered h.unit (r := 1) (by norm_num)
  have hg := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (x/8)
    (by positivity)).comp (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp h.large)
  simp only [Function.comp_def,rpow_one] at hg
  have hg' := hg.const_mul (B*K*(q Colour/c))
  rw [mul_zero] at hg'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg' ?_ ?_
  · exact .of_forall fun i => mul_nonneg (mul_nonneg hB (exp_pos _).le)
      (mul_nonneg (by unfold rectangleTrace; positivity)
        (div_nonneg (by unfold q; positivity) (h.positive i).le))
  filter_upwards [hk,Tendsto.eventually ht (lt_mem_nhds (half_lt_self hx))] with i h₁ h₂
  have hn : (0:ℝ) < N i := by exact_mod_cast NeZero.pos _
  have hh := (lt_div_iff₀ hn).mp h₂
  have h₃ := (hl _ (NeZero.pos (N i))).trans (mean_le_ceiling _ γ₀ (NeZero.pos _))
  rw [rpow_one] at h₃
  have hq : 0 ≤ q Colour := Nat.cast_nonneg _
  have h₄ := div_le_div_of_nonneg_left hq (div_pos hc hn) h₃
  refine le_trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (show -(T i:ℝ)/4 ≤ -(x/8)*(N i:ℝ)
      by linarith)) hB)
    (mul_le_mul h₁ h₄ (div_nonneg hq (h.positive _).le) hK.le)
    (mul_nonneg (by unfold rectangleTrace; positivity)
      (div_nonneg hq (h.positive _).le)) (by positivity)) ?_
  rw [div_div_eq_mul_div]
  exact le_of_eq (by ring)

theorem Realization.tilted_short (H : TorusBound Colour normalization)
    (hw : |w| ≤ H.height) (hw' : exp (π*|w|) ≤ 2)
    (ht : Ratio v T N x) (hx : 0 < x) (hu : Ratio v U N y) (hy : 0 < y) :
    ∃ K : ℝ, 0 < K ∧ ∃ e : ι → ℝ, Tendsto e v (𝓝 0) ∧ ∀ᶠ i in v,
      ∀ k : ℕ, ∀ F : Finset (PairIndex (N i)),
        ∑ p ∈ F, ‖tiltedSignal (S i) f (ceiling f γ₀ (N i)) w (T i) (U i) k p‖ ≤
          K * (∑ p ∈ F, charge (S i) f (ceiling f γ₀ (N i))
            (Contact.width (x/8) (N i)) (Contact.width (y/8) (N i)) p) + e i := by
  let B := x+y
  let K := exp (2 * penalty Colour * B)
  have h₁ := h.arc_error H hw ht hx hu hy K (exp_pos _).le
  have h₂ := h.arc_error H (w := 0) (by rw [abs_zero]; exact H.positive.le) hu hy
    (Contact.width_ratio h.large (show 0 < x/8 by positivity)) (by positivity) (K^2)
    (sq_nonneg _)
  have he := h₁.add h₂
  rw [zero_add] at he
  refine ⟨K^2, by unfold K; positivity, _, he, ?_⟩
  filter_upwards [shortened ht h.large hx (show x < B by unfold B; linarith),
    shortened hu h.large hy (show y < B by unfold B; linarith)] with i ht' hu'
  intro k F
  rw [← add_assoc]
  exact tilted_residual (h.basis i) h.unit hw' (h.positive i) ht'.1 hu'.1 ht'.2 hu'.2 k F

end Quench.Potts.Three.Magnetic.Dilation
