import Kpz.Transport.MomentsHigh
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Continuity of the current spectral moments on the open integrability range. -/
noncomputable section
open Filter Set MeasureTheory Real Matrix
open scoped Topology BoundedContinuousFunction
namespace Kpz.Transport

open Kpz.Setting Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d]

private theorem capped_power {r R : ℝ} (hR : 0 < R) :
    ∃ g : ℝ →ᵇ ℝ, ∀ x : ℝ, x ≠ 0 → g x = min (|x|^r) R := by
  rcases le_or_gt 0 r with hr | hr
  · let g := fun x : ℝ => min (|x|^r) R
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup g
      ((continuous_abs.rpow_const fun _ => Or.inr hr).min continuous_const) R (fun x => ?_),fun _ _ => rfl⟩
    rw [Real.norm_of_nonneg (show 0 ≤ g x by exact le_min (Real.rpow_nonneg (abs_nonneg x) _) hR.le)]
    exact min_le_right _ _
  · let a := R^r⁻¹
    have ha : 0 < a := Real.rpow_pos_of_pos hR _
    have he : a^r = R := Real.rpow_inv_rpow hR.le hr.ne
    let g := fun x : ℝ => (max a |x|)^r
    have hc : Continuous g := (continuous_const.max continuous_abs).rpow_const fun x => Or.inl (ha.trans_le (le_max_left a |x|)).ne'
    have hR' (x : ℝ) : g x ≤ R := he ▸ Real.rpow_le_rpow_of_nonpos ha (le_max_left a |x|) hr.le
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup g hc R (fun x => ?_), fun x hx => ?_⟩
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (ha.le.trans (le_max_left a |x|)) _)]
      exact hR' _
    · change (max a |x|)^r = _
      rcases le_total a |x| with h | h
      · rw [max_eq_right h, min_eq_left (he ▸ Real.rpow_le_rpow_of_nonpos ha h hr.le)]
      · rw [max_eq_left h,he,min_eq_right (he ▸ Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hx) h hr.le)]

private theorem power_trunc_error {r R s M : ℝ} (hR : 0 < R) (hs : 0 < s) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hi : Integrable (fun ω : ℝ => |ω|^r) μ) (hi' : Integrable (fun ω : ℝ => |ω|^(r*(1+s))) μ)
    (hM : (∫ ω : ℝ, |ω|^(r*(1+s)) ∂μ) ≤ M) (hg : ℝ →ᵇ ℝ) (hge : ∀ᵐ ω ∂μ, hg ω = min (|ω|^r) R) :
    |(∫ ω : ℝ, |ω|^r ∂μ) - ∫ ω, hg ω ∂μ| ≤ M/R^s := by
  have hgi : Integrable (fun x : ℝ => hg x) μ := hg.integrable (μ := μ)
  rw [← integral_sub hi hgi]
  have hbase (x : ℝ) : 0 ≤ |x|^r := Real.rpow_nonneg (abs_nonneg _) _
  have hnn : 0 ≤ᵐ[μ] fun ω => |ω|^r - hg ω := hge.mono fun ω hw => by change 0 ≤ |ω|^r-hg ω; rw [hw]; exact sub_nonneg.mpr (min_le_left _ _)
  rw [abs_of_nonneg (integral_nonneg_of_ae hnn)]
  calc _ ≤ ∫ ω, |ω|^(r*(1+s))/R^s ∂μ := by
          apply integral_mono_ae (hi.sub hgi) (hi'.div_const _) 
          filter_upwards [hge] with x hx
          change |x|^r-hg x ≤ _
          rw [hx]
          rcases le_total (|x|^r) R with hl | hl
          · rw [min_eq_left hl, sub_self]; positivity
          · rw [min_eq_right hl, le_div_iff₀ (Real.rpow_pos_of_pos hR _), Real.rpow_mul (abs_nonneg x),
              show 1+s=s+1 by ring, Real.rpow_add_one (hR.trans_le hl).ne']
            have hx' := Real.rpow_le_rpow hR.le hl hs.le
            calc (|x|^r-R)*R^s ≤ |x|^r*R^s := by gcongr; linarith
              _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hx' (hbase x)
    _ ≤ _ := by rw [integral_div]; exact div_le_div_of_nonneg_right hM (Real.rpow_nonneg hR.le _)

end Kpz.Transport

namespace Kpz.LaxChain

open Kpz.Transport

/-- `k ↦ ∫ |ω|^r dI_k` is continuous for `r > -2/3`, for every regular chain. -/
theorem continuous_current_power (c : LConsts) (M : ℕ → ℝ) {r : ℝ} (hr : -(2/3) < r)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (X : LChain c H) (hX : X.Regular M) :
    Continuous fun k : ℝ => ∫ ω : ℝ, |ω|^r ∂X.I k := by
  obtain ⟨s,hs,hrs⟩ : ∃ s : ℝ, 0 < s ∧ -(2/3) < r*(1+s) := by
    rcases le_or_gt 0 r with h | h
    · exact ⟨1,by norm_num,by linarith⟩
    · refine ⟨(r+2/3)/(-2*r), div_pos (by linarith) (by linarith), ?_⟩
      have he : r*(1+(r+2/3)/(-2*r)) = (r-2/3)/2 := by field_simp [h.ne]; ring
      rw [he]; linarith
  obtain ⟨M₁,H₁⟩ := current_power_bound c M hrs
  obtain ⟨M',H'⟩ := current_power_bound c M hr
  rw [Metric.continuous_iff]
  intro k ε hε
  have hlim : Tendsto (fun R : ℝ => M₁/R^s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hs)
  obtain ⟨R,hR,hsmall⟩ := ((eventually_gt_atTop (0:ℝ)).and (hlim.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)))).exists
  obtain ⟨g,hg⟩ := capped_power (r := r) hR
  have hen (v : ℝ) := by
    haveI := X.isFiniteMeasure_I v
    exact power_trunc_error hR hs (X.I v) (H' H X hX v).1 (H₁ H X hX v).1
      (H₁ H X hX v).2 g ((current_ae_ne_zero X v).mono hg)
  obtain ⟨δ,hδ,h⟩ := Metric.continuous_iff.mp (hX.continuous_integral g) k (ε/4) (by positivity)
  refine ⟨δ,hδ,fun a ha => ?_⟩
  have hk := hen k
  have ha' := hen a
  have hc := h a ha
  rw [Real.dist_eq,abs_lt] at hc ⊢
  rw [abs_le] at hk ha'
  change M₁/R^s < ε/4 at hsmall
  constructor <;> linarith [hc.1,hc.2,hk.1,hk.2,ha'.1,ha'.2]

/-- **thm:freq-moments(iii)**: for `p > 4/3`, `m_p(k)/D_k² → ∫_{ω ≠ 0} |ω|^{p-2} dI_0 > 0`, for every
regular chain. -/
theorem freq_moment_limit (c : LConsts) (M : ℕ → ℝ) {p : ℝ} (hp : 4/3 < p)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (X : LChain c H) (hX : X.Regular M) :
    Integrable (fun ω : ℝ => |ω|^(p-2)) (X.I 0) ∧
    0 < ∫ ω in {0}ᶜ, |ω|^(p-2) ∂X.I 0 ∧
    Tendsto (fun k => freqMoment (X.S k) p / (Dk k)^2) (𝓝[≠] (0:ℝ))
      (𝓝 (∫ ω in {0}ᶜ, |ω|^(p-2) ∂X.I 0)) := by
  have hr : -(2/3) < p-2 := by linarith
  obtain ⟨M₁,H₁⟩ := current_power_bound c M hr
  obtain ⟨l,hl,h⟩ := current_lower_power c M hr
  have hrst : (X.I 0).restrict {0}ᶜ = X.I 0 :=
    Measure.restrict_eq_self_of_ae_mem (current_ae_ne_zero X 0)
  rw [hrst]
  refine ⟨(H₁ H X hX 0).1,hl.trans_le (h H X hX 0),?_⟩
  apply ((continuous_current_power c M hr X hX).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [eventually_Dk_pos] with k hk
  rw [ward_moment X (by linarith) k]
  field_simp

end Kpz.LaxChain

namespace Kpz.Transport

open Kpz.Setting Kpz.ZeroMomentum

variable {d : ℕ} [NeZero d]

theorem continuous_current_power (hd : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ}
    (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) {r : ℝ} (hr : -(2/3) < r) :
    Continuous fun k : ℝ => ∫ ω : ℝ, |ω|^r ∂Ik q k := by
  obtain ⟨c,-,hX⟩ := swap_regular hd
  obtain ⟨X,hR,hI,-,-⟩ := hX q hqH hq0 hq
  exact hI ▸ LaxChain.continuous_current_power _ _ hr X hR

end Kpz.Transport
namespace Kpz.Main
open Kpz.Setting
open Kpz.Transport
variable {d : ℕ} [NeZero d]
theorem frequency_moment_limit (hd : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ} (hqH : qᴴ = q)
    (hq0 : q ≠ 0) (hq : trace q = 0) {p : ℝ} (hp : 4/3 < p) :
    Integrable (fun ω : ℝ => |ω|^(p-2)) (Ik q 0) ∧
    0 < ∫ ω in {0}ᶜ, |ω|^(p-2) ∂Ik q 0 ∧
    Tendsto (fun k => freqMoment (Sk q k) p / (Dk k)^2) (𝓝[≠] (0:ℝ))
      (𝓝 (∫ ω in {0}ᶜ, |ω|^(p-2) ∂Ik q 0)) := by
  obtain ⟨c,-,hX⟩ := swap_regular hd
  obtain ⟨X,hR,hI,hS,-⟩ := hX q hqH hq0 hq
  have h := LaxChain.freq_moment_limit _ _ hp X hR
  rw [hI, hS] at h
  exact h
end Kpz.Main
