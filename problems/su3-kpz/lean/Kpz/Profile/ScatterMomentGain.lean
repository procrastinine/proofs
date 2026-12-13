import Kpz.Profile.ScatterMomentCurrent
import Kpz.Profile.ScatterOpticalPositive
import Kpz.Profile.ScatterOpticalNumerical

/-!
# A lower bound for the optical coefficient from two rows

At rapidities ±rs the limiting loss is bounded below by a rational
function of r and the variance ratio c. In the simultaneous scaling
of the row width and the smoothing scale, the bounded contribution
of the single local current insertion disappears.
-/

noncomputable section
open Matrix Real MeasureTheory Filter Set Topology

namespace Kpz.Profile
open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum

variable {d a s : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {G : ℝ → ℝ}

namespace Optical

def lossRatio (c r : ℝ) := 4*r^2*c / (4*r^2+c)

def mixedGain (c r A : ℝ) :=
  let V := r^2+1/4
  (4*r*A/V-2*V*A^4)*lossRatio c r

lemma tendsto_lossBound (hd : 2 ≤ d) (ha₁ : 1 ≤ a) (ha : a < d) (r : ℝ) :
    Tendsto (fun s : ℕ => lossBound d a s (r*s)/(s:ℝ)^2) atTop
      (𝓝 (lossRatio (varianceRatio d a) r)) := by
  have hγ := tendsto_rowVariance d a
  have hc := varianceRatio_pos hd ha₁ ha
  have he := (hγ.const_mul (4*r^2)).div (hγ.const_add (4*r^2))
    (show 4*r^2+varianceRatio d a ≠ 0 by positivity)
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with s hs
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hγ' := rowVariance_pos hd ha₁ ha hs
  simp only [Pi.div_apply,lossBound]
  field_simp

lemma scaled_mixed (hd : 2 ≤ d) (hh : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0)
    (ha₁ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s) (r : ℝ) {A : ℝ} (hA : 0 < A) :
    let w := rowDenom a s (r*s)/(s:ℝ)^2
    let l := lossBound d a s (r*s)/(s:ℝ)^2
    let v := (A/(s:ℝ))^3
    (4*r*A/w - 2*w*A^4)*l ≤
      v^(1/3:ℝ)*smoothCurrent (Ik q 0) v + (6+4*d)*A/(s:ℝ) := by
  intro w l v
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hu : 0 < A/(s:ℝ) := by positivity
  have hv : 0 < v := pow_pos hu 3
  have he : v^(1/3:ℝ) = A/(s:ℝ) := by
    unfold v
    rw [←Real.rpow_natCast_mul hu.le]
    norm_num
  have h := mul_le_mul_of_nonneg_left (mixed_optical hd hh h₀ ht ha₁ ha hs
    (r*(s:ℝ)) hv) hu.le
  rw [he]
  refine le_trans (le_of_eq ?_) (h.trans_eq (by ring))
  have hW := zero_lt_one.trans_le (rowDenom_ge ha₁ hs (r*(s:ℝ)))
  unfold w l v
  field_simp

end Optical

open Optical

theorem StrongLimit.mixed_amplitudes (h : StrongLimit q G)
    (hd : 2 ≤ d) (hh : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0)
    (ha₁ : 1 ≤ a) (ha : a < d) (r A : ℝ) :
    mixedGain (varianceRatio d a) r A ≤ normalizer * G 0 ∧
    mixedGain (varianceRatio d a) r A ≤ smoothNormalizer * coefficient G := by
  have hb (r A : ℝ) (ha' : 0 < A) : mixedGain (varianceRatio d a) r A ≤ normalizer * G 0 := by
    have hv : 0 < r^2+1/4 := by positivity
    have hw := tendsto_rowDenom a r
    have hl := tendsto_lossBound hd ha₁ ha r
    have hL := (((tendsto_const_nhds (x := 4*r*A)).div hw hv.ne').sub
      ((hw.const_mul 2).mul_const (A^4))).mul hl
    have hR := (h.smooth_limit hd hh h₀ ht).comp (tendsto_scaled_power ha'
      (by decide : (3:ℕ) ≠ 0))
    have hZ : Tendsto (fun s : ℕ => (6+4*d)*A/(s:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have he := le_of_tendsto_of_tendsto hL (hR.add hZ)
      ((eventually_ge_atTop (1:ℕ)).mono fun s hs => scaled_mixed hd hh h₀ ht ha₁ ha hs r ha')
    rwa [add_zero] at he
  have hL : mixedGain (varianceRatio d a) r A ≤ normalizer * G 0 := by
    rcases lt_trichotomy 0 A with hp | hp | hp
    · exact hb _ _ hp
    · subst A
      simpa [mixedGain] using mul_nonneg normalizer_pos.le (h.nonneg 0)
    · rw [show mixedGain (varianceRatio d a) r A = mixedGain (varianceRatio d a) (-r) (-A)
        by unfold mixedGain lossRatio; ring]
      exact hb _ _ (neg_pos.mpr hp)
  refine ⟨hL,hL.trans_eq ?_⟩
  have hn := momentNormalizer_pos (by norm_num : (0:ℝ) < 4/3) (by norm_num)
  rw [coefficient,smoothNormalizer_eq]
  field_simp

end Kpz.Profile
