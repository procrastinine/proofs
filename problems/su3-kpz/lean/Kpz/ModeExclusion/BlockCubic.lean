import Kpz.ModeExclusion.BlockConservation

/-!
# Cubic terms at fixed lag

Any uniformly bounded pulse paired against the conserved spin
has its static limit in both time orders. Applying this to the
third power gives the coefficient three in the cumulant.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}

open Real MeasureTheory Kpz.Profile Kpz.Transport Kpz.Profile.UniformColour
open Kpz.Profile.UniformColour.Certificate Kpz.Profile.UniformColour.Certificate.Clock
open scoped ENNReal

variable {G : ℝ → ℝ} {N M t : ℕ}

def powerCorr (q : Matrix (Fin d) (Fin d) ℂ) (N t M k l : ℕ) :=
  (⟪forward (powerPulse q N M k) N t,powerPulse q N M l⟫_ℂ).re

lemma spin_pairing {X Y : ℕ → ℕ → Hs d} {z B : ℝ}
    (hs : Tendsto (fun p : ℕ × ℕ => ‖forward (X p.1 p.2) p.2 t - X p.1 p.2‖)
      spatialLimit (𝓝 0))
    (hb : ∀ᶠ p : ℕ × ℕ in spatialLimit, ‖Y p.1 p.2‖ ≤ B)
    (hz : Tendsto (fun p : ℕ × ℕ => (⟪Y p.1 p.2,X p.1 p.2⟫_ℂ).re) spatialLimit (𝓝 z)) :
    Tendsto (fun p : ℕ × ℕ => (⟪forward (Y p.1 p.2) p.2 t,X p.1 p.2⟫_ℂ).re)
      spatialLimit (𝓝 z) ∧
    Tendsto (fun p : ℕ × ℕ => (⟪forward (X p.1 p.2) p.2 t,Y p.1 p.2⟫_ℂ).re)
      spatialLimit (𝓝 z) := by
  have hi (W : ℕ → ℕ → Hs d) (hw : ∀ᶠ p : ℕ × ℕ in spatialLimit, ‖W p.1 p.2‖ ≤ B) :
      Tendsto (fun p : ℕ × ℕ => (⟪W p.1 p.2,forward (X p.1 p.2) p.2 t-X p.1 p.2⟫_ℂ).re)
        spatialLimit (𝓝 0) := by
    have he := hs.const_mul B
    rw [mul_zero] at he
    refine squeeze_zero_norm' ?_ he
    filter_upwards [hw] with p hp
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hp (norm_nonneg _)))
  constructor
  · have hw := hi (fun M N => forward (Y M N) N t) (by simpa only [forward,Bond.norm_U] using hb)
    simpa only [inner_sub_right,forward,Bond.inner_U,Complex.sub_re,sub_sub_cancel,sub_zero]
      using hz.sub hw
  · have hw := hz.add (hi Y hb)
    simp only [inner_sub_right,Complex.sub_re,add_sub_cancel,add_zero] at hw
    refine hw.congr' (.of_forall fun p => ?_)
    rw [← inner_conj_symm (Y p.1 p.2),Complex.conj_re]

set_option maxHeartbeats 600000 in
theorem mixed_limits (h : StrongLimit q G) (hd : 2 ≤ d) (hh : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) (hn : chi q = 1) (t : ℕ) :
    Tendsto (fun p : ℕ × ℕ => powerCorr q p.2 t p.1 1 1) spatialLimit (𝓝 1) ∧
    Tendsto (fun p : ℕ × ℕ => powerCorr q p.2 t p.1 3 1) spatialLimit (𝓝 3) ∧
    Tendsto (fun p : ℕ × ℕ => powerCorr q p.2 t p.1 1 3) spatialLimit (𝓝 3) := by
  have hs := first_conservation h hd hh h0 ht hn t
  refine ⟨(spin_pairing (X:=fun M N => powerPulse q N M 1) (z:=1)
      (Y:=fun M N => powerPulse q N M 1) (B:=1) hs ?_ ?_).1,
    spin_pairing (X:=fun M N => powerPulse q N M 1) (z:=3)
      (Y:=fun M N => powerPulse q N M 3) (B:=4) hs ?_ ?_⟩
  · filter_upwards [positive_blocks] with p hp
    nlinarith only [first_norm hh ht hn hp.2 hp.1]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [positive_blocks] with p hp
    rw [first_pair hh ht hp.1,unit_second hh ht hn hp.2,Complex.one_re]
  · rw [spatialLimit,eventually_curry_iff]
    filter_upwards [eventually_gt_atTop (0:ℕ)] with M hM
    filter_upwards [third_bound hh ht hn] with N hN
    exact hN M hM
  · have hr : Tendsto (fun N => (blockMoment q N 4).re) atTop (𝓝 3) := by
      simpa [Function.comp_def] using (Complex.continuous_re.tendsto _).comp (block_fourth hh ht hn)
    refine (microscopic_limit hr).congr' ?_
    filter_upwards [positive_blocks] with p hp
    rw [first_pair hh ht hp.1]

end Kpz.ModeExclusion.Microscopic
