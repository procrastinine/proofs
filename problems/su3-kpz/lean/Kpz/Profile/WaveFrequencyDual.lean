import Kpz.Profile.ScatterOpticalVariance
import Kpz.Profile.WaveFrequencyCurrent
import Kpz.Profile.WaveFrequencyTest
import Kpz.Profile.ScatterOpticalSquare

/-!
# A simultaneous row and momentum limit

Choose the momentum to be the squared ratio of a fixed positive
number to the integer row width. This gives the required scaling
exactly, without rounding any continuous parameter. The squared
overlap inequality can then be evaluated by ordinary real limits.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Kpz.Profile

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ ν : ProbabilityMeasure ℝ}

namespace Optical

variable {α β r : ℝ}

lemma dual_scale {s W : ℝ} (hs : 0 < s) (hα : 0 < α) (hW : 0 < W)
    (r β γ D E : ℝ) :
    let k := (α/s)^2
    let b := β/|k|^(3/2:ℝ)
    let J := W/s^2
    let Y := γ/s^2
    let ρ := D^2/|k|^2
    let a := 1+2*β*r*α*Y/J*ρ
    let A := 1+2*b*(r*s)*γ/W*D^2
    let B := W-γ
    A^2+B*(B-A)*D^2 ≤ (1+W*(W-1)*D^2)*E^2 →
    a^2 + α^4*(J-Y)*(J-Y-a/s^2)*ρ ≤
      (1+α^4*J*(J-1/s^2)*ρ)*E^2 := by
  intro k b J Y ρ a A B h
  have hk : 0 < k := by unfold k; positivity
  have h₀ : |k|^(3/2:ℝ) = (α/s)^3 := by
    rw [abs_of_pos hk]
    unfold k
    rw [←Real.rpow_natCast_mul (by positivity : 0 ≤ α/s)]
    norm_num
  have ha : a = A := by
    unfold a A b J Y ρ
    rw [h₀,abs_of_pos hk]
    unfold k
    field_simp
  have hb : α^4*(J-Y)*(J-Y-a/s^2)*ρ = B*(B-A)*D^2 := by
    rw [ha]
    unfold B J Y ρ
    rw [abs_of_pos hk]
    unfold k
    field_simp
  have hc : α^4*J*(J-1/s^2)*ρ = W*(W-1)*D^2 := by
    unfold J ρ
    rw [abs_of_pos hk]
    unfold k
    field_simp
  rw [hb,hc,ha]
  exact h

lemma rectangular_dual_inequality (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    {j : ℕ} (hj₁ : 1 ≤ j) (hj : j ≤ d) (hα : 0 < α) (r β : ℝ) {s : ℕ} (hs : 1 ≤ s) :
    let k := (α/(s:ℝ))^2
    let J := rowDenom j s (r*s)/(s:ℝ)^2
    let Y := rowVariance d j s/(s:ℝ)^2
    let ρ := Dk k^2/|k|^2
    let a := 1+2*β*r*α*Y/J*ρ
    let E := ∫ x, Real.sqrt (1+(β/|k|^(3/2:ℝ))^2*x^2) ∂Sk q k
    a^2 + α^4*(J-Y)*(J-Y-a/(s:ℝ)^2)*ρ ≤
      (1+α^4*J*(J-1/(s:ℝ)^2)*ρ)*E^2 := by
  intro k J Y ρ a E
  have hw := zero_lt_one.trans_le (rowDenom_ge hj₁ hs (r*s))
  have hs' : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  exact dual_scale hs' hα hw r β (rowVariance d j s) (Dk k) E
    (square_rectangular_overlaps hd hH h0 ht hj₁ hj hs (r*s) (β/|k|^(3/2:ℝ)) k)

lemma scaled_dual_inequality (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    (hα : 0 < α) (r β : ℝ) {s : ℕ} (hs : 1 ≤ s) :
    let k := (α/(s:ℝ))^2
    let J := Wu s (r*s)/(s:ℝ)^2
    let Y := gam d s/(s:ℝ)^2
    let ρ := Dk k^2/|k|^2
    let a := 1+2*β*r*α*Y/J*ρ
    let E := ∫ x, Real.sqrt (1+(β/|k|^(3/2:ℝ))^2*x^2) ∂Sk q k
    a^2 + α^4*(J-Y)*(J-Y-a/(s:ℝ)^2)*ρ ≤
      (1+α^4*J*(J-1/(s:ℝ)^2)*ρ)*E^2 := by
  simpa only [rowDenom_one,rowVariance_one hd] using
    rectangular_dual_inequality hd hH h0 ht le_rfl (show 1 ≤ d by omega) hα r β hs

theorem rectangular_dual_limit (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ)
    {j : ℕ} (hj₁ : 1 ≤ j) (hj : j ≤ d) (hα : 0 < α) (r β : ℝ) :
    let V := r^2 + 1/4
    let c := varianceRatio d j
    let E := ∫ x, Real.sqrt (1+β^2*x^2) ∂μ
    (1+2*β*r*α*c/V)^2 + α^4*(V-c)^2 ≤ (1+α^4*V^2)*E^2 := by
  intro V c E
  let k := fun s : ℕ => (α/(s:ℝ))^2
  let J := fun s : ℕ => rowDenom j s (r*s)/(s:ℝ)^2
  let Y := fun s : ℕ => rowVariance d j s/(s:ℝ)^2
  let ρ := fun s : ℕ => Dk (k s)^2/|k s|^2
  let a := fun s => 1+2*β*r*α*Y s/J s*ρ s
  have hV : 0 < V := by unfold V; positivity
  have hk : Tendsto k atTop (𝓝[≠] 0) :=
    (tendsto_scaled_power hα (by norm_num : (2:ℕ) ≠ 0)).mono_right (nhdsGT_le_nhdsNE 0)
  have hJ : Tendsto J atTop (𝓝 V) := tendsto_rowDenom j r
  have hY : Tendsto Y atTop (𝓝 c) := tendsto_rowVariance d j
  have hρ : Tendsto ρ atTop (𝓝 1) := Frequency.ratio_limit.comp hk
  have ha : Tendsto a atTop (𝓝 (1+2*β*r*α*c/V)) := by
    have he := ((((hY.const_mul (2*β*r*α)).div hJ hV.ne').mul hρ).const_add 1)
    rw [mul_one] at he
    exact he
  have hs : Tendsto (fun s : ℕ => (s:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have he := (h.frequency_test hd hH h0 ht hμ β).comp hk
  have hl := (ha.pow 2).add
    ((((hJ.sub hY).const_mul (α^4)).mul ((hJ.sub hY).sub (ha.div_atTop hs))).mul hρ)
  have hu := (((((hJ.const_mul (α^4)).mul
    (hJ.sub ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hs))).mul hρ).const_add 1).mul (he.pow 2))
  rw [sub_zero,mul_one,mul_assoc (α^4),← sq] at hl hu
  exact le_of_tendsto_of_tendsto hl hu (by
    filter_upwards [eventually_ge_atTop 1] with s hs
    exact rectangular_dual_inequality hd hH h0 ht hj₁ hj hα r β hs)

theorem dual_limit (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ)
    (hα : 0 < α) (r β : ℝ) :
    let V := r^2 + 1/4
    let m := (d:ℝ)+1
    let E := ∫ x, Real.sqrt (1+β^2*x^2) ∂μ
    (1+2*β*r*α/(m*V))^2 + α^4*(V-1/m)^2 ≤ (1+α^4*V^2)*E^2 := by
  simpa only [varianceRatio_one hd,mul_one_div,div_div] using
    rectangular_dual_limit h hd hH h0 ht hμ le_rfl (show 1 ≤ d by omega) hα r β

end Optical
end Kpz.Profile
