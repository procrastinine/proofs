import Kpz.Profile.ScatterMomentScale
import Kpz.Profile.WaveFrequencyTest

/-!
# Mixed rows as a test of the full frequency law

The relative product of two rectangular rows bounds a family of
square-root test functions. The denominator keeps the momentum
dependence that disappears in the zero-momentum optical estimate.
-/

noncomputable section

open Matrix Real MeasureTheory Filter Set Topology
namespace Kpz.Profile
open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum

variable {d a s : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ : ProbabilityMeasure ℝ} {α r u β b : ℝ}

namespace Optical
open Kpz.LaxFamily Kpz.CurrentBound Scatter Scatter.RectangleModule Cut

lemma test_one_le {ν : Measure ℝ} [IsProbabilityMeasure ν] (hi : Integrable abs ν) (b : ℝ) :
    1 ≤ ∫ x, Real.sqrt (1+b^2*x^2) ∂ν := by
  refine le_trans (le_of_eq ?_) (integral_mono (integrable_const (1:ℝ))
    (Frequency.sqrt_integrable hi b) ?_)
  · simp
  intro x
  rw [Real.le_sqrt (by positivity) (by positivity)]
  simp
  positivity

lemma finite_curve (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0)
    (ha₁ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s) (hu : 0 ≤ u) (hb : 0 ≤ b) (k : ℝ) :
    let W := rowDenom a s u
    let γ := rowVariance d a s
    let P := 1+W*(W-1)*Dk k^2
    1+(4*b*u/W-2*W)*lossBound d a s u*Dk k^2/P ≤
      (∫ x, Real.sqrt (1+b^2*x^2) ∂Sk q k)+b*Dk k^2*(4*u*γ*Dk k^2+(6+4*d)) := by
  intro W γ P
  have hw : 1 ≤ W := rowDenom_ge ha₁ hs u
  have hw' := zero_lt_one.trans_le hw
  have hm : 0 ≤ W-1 := by linarith
  have hp : 0 < P := by unfold P;positivity
  have hg : 0 < γ := rowVariance_pos hd ha₁ ha hs
  rcases le_total (4*b*u/W-2*W) 0 with h | h
  · have := (swapBond d).Sk_prob hq h₀ ht k
    have hi := integrable_abs_of_ward (Ik_univ hq h₀ ht k) (Sk_ward hq h₀ ht k)
    have hn := mul_nonpos_of_nonpos_of_nonneg h (lossBound_nonneg hd ha₁ ha hs u)
    refine add_le_add (test_one_le hi b) ((div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg _)) hp.le).trans (by positivity))
  obtain ⟨S,hS,hP,_⟩ := permLaxFamilyExists d hd
  let R := exteriorRectangle ha.le s
  obtain ⟨Q,hQ,hQ₀,hQt,hL⟩ := select_charge R hS ha₁ ha hs u
  let L := rowLoss R hS ha₁ ha Q (-u) u
  obtain ⟨hl,hl'⟩ := rowLoss_range R hS ha₁ ha hQ hQ₀ hQt (-u) u
  have hk := crossed_lower hw hu (le_refl L) hl' hl k
  have hε := (abs_le.mp ((Complex.abs_re_le_norm _).trans
    (rowLag_zero_bound R hS ha₁ ha hP hs hQ hQ₀ hQt (-u) u))).1
  have hr := row_product_dual R hS hP ha₁ ha hs hQ hQ₀ hQt u k b
  rw [(Kpz.Main.spectral_charge_independence hd hq h₀ ht hQ hQ₀ hQt k).1]
  refine le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL h) (sq_nonneg _)) hp.le)) ?_
  have he : (4*b*u/W-2*W)*L*Dk k^2/P =
      b*Dk k^2*(4*u*L/(W*P))-Dk k^2*L*(2*W-1)/P-Dk k^2*L/P := by
    field_simp
    ring
  rw [he]
  have he' : 0 ≤ Dk k^2*L/P := div_nonneg (mul_nonneg (sq_nonneg _) hl) hp.le
  unfold L P γ W at *
  linear_combination hr + b*Dk k^2*hk + b*Dk k^2*hε + he'


set_option maxHeartbeats 600000 in
theorem scaled_curve (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0)
    (ha₁ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s) (hr : 0 ≤ r) (hα : 0 < α) (hβ : 0 ≤ β) :
    let k := (α/(s:ℝ))^2
    let J := rowDenom a s (r*s)/(s:ℝ)^2
    let Y := rowVariance d a s/(s:ℝ)^2
    let B := lossBound d a s (r*s)/(s:ℝ)^2
    let ρ := Dk k^2/|k|^2
    let P := 1+α^4*J*(J-1/(s:ℝ)^2)*ρ
    1+(4*β*r*α/J-2*J*α^4)*B*ρ/P ≤
      (∫ x, Real.sqrt (1+(β/|k|^(3/2:ℝ))^2*x^2) ∂Sk q k) +
        β*(4*r*α^5*Y*ρ^2/(s:ℝ)^2 + (6+4*d)*α*ρ/s) := by
  intro k J Y B ρ P
  let W := rowDenom a s (r*s)
  let b := β/|k|^(3/2:ℝ)
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hk : 0 < k := by unfold k;positivity
  have hW : 0 < W := zero_lt_one.trans_le (rowDenom_ge ha₁ hs _)
  have he : |k|^(3/2:ℝ) = (α/(s:ℝ))^3 := by
    rw [abs_of_pos hk]
    unfold k
    rw [←Real.rpow_natCast_mul (by positivity : 0 ≤ α/(s:ℝ))]
    norm_num
  have hP : P = 1+W*(W-1)*Dk k^2 := by
    unfold P J ρ W
    rw [abs_of_pos hk]
    unfold k
    field_simp
  have hl : (4*β*r*α/J-2*J*α^4)*B*ρ =
      (4*b*(r*s)/W-2*W)*lossBound d a s (r*s)*Dk k^2 := by
    change (4*β*r*α/(W/(s:ℝ)^2)-2*(W/(s:ℝ)^2)*α^4)*B*ρ = _
    unfold B ρ b
    rw [he,abs_of_pos hk]
    unfold k
    field_simp
  have hb : 0 ≤ b := by unfold b;positivity
  rw [hl,hP]
  refine (finite_curve hd hq h₀ ht ha₁ ha hs (mul_nonneg hr hs'.le) hb k).trans_eq ?_
  congr 1
  unfold Y ρ b
  rw [he,abs_of_pos hk]
  unfold k
  field_simp

end Optical

open Optical

theorem StrongLimit.frequency_mixed_test (H : StrongLimit q G)
    (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ)
    (ha₁ : 1 ≤ a) (ha : a < d) (hr : 0 ≤ r) (hα : 0 < α) (hβ : 0 ≤ β) :
    let V := r^2+1/4
    let c := varianceRatio d a
    1+(4*β*r*α/V-2*V*α^4)*lossRatio c r/(1+α^4*V^2) ≤
      ∫ x, Real.sqrt (1+β^2*x^2) ∂μ := by
  intro V c
  let k := fun s : ℕ => (α/(s:ℝ))^2
  let J := fun s : ℕ => rowDenom a s (r*s)/(s:ℝ)^2
  let ρ := fun s => Dk (k s)^2/|k s|^2
  have hV : 0 < V := by unfold V;positivity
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
  have hL := ((((((tendsto_const_nhds (x := 4*β*r*α)).div hJ hV.ne').sub
    ((hJ.const_mul 2).mul_const (α^4))).mul hB).mul hρ).div hU
    (show 1+α^4*V^2 ≠ 0 by positivity)).const_add 1
  have hE := ((((hY.const_mul (4*r*α^5)).mul (hρ.pow 2)).div_atTop hs).add
    ((hρ.const_mul ((6+4*d)*α)).div_atTop tendsto_natCast_atTop_atTop)).const_mul β
  have hR := ((H.frequency_test hd hq h₀ ht hμ β).comp hk).add hE
  rw [mul_one] at hL
  rw [add_zero,mul_zero,add_zero] at hR
  exact le_of_tendsto_of_tendsto hL hR
    ((eventually_ge_atTop 1).mono fun s hs => scaled_curve hd hq h₀ ht ha₁ ha hs hr hα hβ)

end Kpz.Profile
