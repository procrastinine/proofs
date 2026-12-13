import Kpz.Profile.WaveFrequencyCurrent
import Kpz.Profile.ScatterMomentFinite
import Kpz.Profile.ScatterMomentGain

/-!
# The joint scaling of the three-phase estimate

Take momentum k equal to (α/s)² at width s and rapidities ±rs.
The crossing loss survives in the limit, whereas the two local
errors vanish with explicit inverse powers of the width.
-/

noncomputable section
open Matrix Real MeasureTheory Filter Set Topology

namespace Kpz.Profile
open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum

variable {d a s : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ : ProbabilityMeasure ℝ} {α r h t : ℝ}

namespace Optical

private lemma rescale_first {s W : ℝ} (hs : 0 < s) (hα : 0 < α) (hw : 1 ≤ W)
    (r h t γ L D M C : ℝ) :
    let k := (α/s)^2
    let J := W/s^2
    let Y := γ/s^2
    let B := L/s^2
    let ρ := D^2/|k|^2
    let P := 1+α^4*J*(J-1/s^2)*ρ
    let U := 1+W*(W-1)*D^2
    (1-2*h^2)*(4*(r*s)*γ*D^2/(W*√U)) + h*(D^2*(4*(r*s)*L/(W*U))) ≤
      2*t^3*M + h*(D^2*(4*(r*s)*γ*D^2+2*C)) →
    (1-2*h^2)*(2*r*α*Y*ρ/(J*√P)) + h*(2*r*α*B*ρ/(J*P)) ≤
      t^3*(M/|k|^(3/2:ℝ)) + h*(2*r*α^5*Y*ρ^2/s^2 + C*α*ρ/s) := by
  intro k J Y B ρ P U hi
  have hk : 0 < k := by unfold k;positivity
  have hw' := zero_lt_one.trans_le hw
  have hm : 0 ≤ W-1 := by linarith
  have hu : 0 < U := by unfold U;positivity
  have he : |k|^(3/2:ℝ) = (α/s)^3 := by
    rw [abs_of_pos hk]
    unfold k
    rw [←Real.rpow_natCast_mul (by positivity : 0 ≤ α/s)]
    norm_num
  have hP : P = U := by
    unfold P U J ρ
    rw [abs_of_pos hk]
    unfold k
    field_simp
  rw [he,hP]
  refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right hi
    (show 0 ≤ 2*(α/s)^3 by positivity)).trans_eq ?_)
  · unfold J Y B ρ
    rw [abs_of_pos hk]
    unfold k
    field_simp
    ring
  · unfold Y ρ
    rw [abs_of_pos hk]
    unfold k
    field_simp
    ring

theorem scaled_first (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0)
    (ha₁ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s) (hr : 0 ≤ r) (hα : 0 < α)
    (hh : 0 ≤ h) (hp : 0 ≤ 1-2*h^2) (ht₀ : 0 < t) (he : t^2 = 1-h^2) :
    let k := (α/(s:ℝ))^2
    let J := rowDenom a s (r*s)/(s:ℝ)^2
    let Y := rowVariance d a s/(s:ℝ)^2
    let B := lossBound d a s (r*s)/(s:ℝ)^2
    let ρ := Dk k^2/|k|^2
    let P := 1+α^4*J*(J-1/(s:ℝ)^2)*ρ
    (1-2*h^2)*(2*r*α*Y*ρ/(J*√P)) + h*(2*r*α*B*ρ/(J*P)) ≤
      t^3*(freqMoment (Sk q k) 1/|k|^(3/2:ℝ)) +
        h*(2*r*α^5*Y*ρ^2/(s:ℝ)^2 + (3+2*d)*α*ρ/s) := by
  intro k J Y B ρ P
  have hS : 0 < (s:ℝ) := by exact_mod_cast hs
  refine rescale_first hS hα (rowDenom_ge ha₁ hs (r*s)) r h t (rowVariance d a s)
    (lossBound d a s (r*s)) (Dk k) (freqMoment (Sk q k) 1) (3+2*d) ?_
  rw [show (2:ℝ)*(3+2*d) = 6+4*d by ring]
  exact finite_first hd hq h₀ ht ha₁ ha hs (mul_nonneg hr hS.le) k hh hp ht₀ he

end Optical

open Optical

theorem StrongLimit.three_phase (H : StrongLimit q G)
    (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ)
    (ha₁ : 1 ≤ a) (ha : a < d) (hr : 0 ≤ r) (hα : 0 < α)
    (hh : 0 ≤ h) (hp : 0 ≤ 1-2*h^2) (ht₀ : 0 < t) (he : t^2 = 1-h^2) :
    let V := r^2+1/4
    let c := varianceRatio d a
    let P := 1+α^4*V^2
    (1-2*h^2)*(2*r*α*c/(V*√P)) + h*(2*r*α*lossRatio c r/(V*P)) ≤
      t^3*freqMoment μ 1 := by
  intro V c P
  let k := fun s : ℕ => (α/(s:ℝ))^2
  let J := fun s : ℕ => rowDenom a s (r*s)/(s:ℝ)^2
  let ρ := fun s => Dk (k s)^2/|k s|^2
  have hV : 0 < V := by unfold V; positivity
  have hP : 0 < P := by unfold P; positivity
  have hk : Tendsto k atTop (𝓝[≠] 0) :=
    (tendsto_scaled_power hα (by norm_num : (2:ℕ) ≠ 0)).mono_right (nhdsGT_le_nhdsNE 0)
  have hJ : Tendsto J atTop (𝓝 V) := tendsto_rowDenom a r
  have hY := tendsto_rowVariance d a
  have hB := tendsto_lossBound hd ha₁ ha r
  have hρ : Tendsto ρ atTop (𝓝 1) := Frequency.ratio_limit.comp hk
  have hs : Tendsto (fun s : ℕ => (s:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hU := ((((hJ.const_mul (α^4)).mul
    (hJ.sub ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hs))).mul hρ).const_add 1)
  rw [sub_zero,mul_one,mul_assoc (α^4),←sq] at hU
  have hL := (((((hY.const_mul (2*r*α)).mul hρ).div (hJ.mul hU.sqrt)
    (mul_pos hV (sqrt_pos.mpr hP)).ne').const_mul (1-2*h^2))).add
    ((((hB.const_mul (2*r*α)).mul hρ).div (hJ.mul hU) (mul_pos hV hP).ne').const_mul h)
  have hM := H.frequency_moment_limit hd hq h₀ ht hμ zero_lt_one (by norm_num)
  rw [mul_one] at hM
  have hE := ((((hY.const_mul (2*r*α^5)).mul (hρ.pow 2)).div_atTop hs).add
    ((hρ.const_mul ((3+2*d)*α)).div_atTop tendsto_natCast_atTop_atTop)).const_mul h
  have hR := ((hM.comp hk).const_mul (t^3)).add hE
  simp only [mul_one] at hL
  rw [add_zero,mul_zero,add_zero] at hR
  exact le_of_tendsto_of_tendsto hL hR
    ((eventually_ge_atTop 1).mono fun s hs => scaled_first hd hq h₀ ht ha₁ ha hs hr hα hh hp ht₀ he)

end Kpz.Profile
