import Kpz.Transport.ScalarEndpoint
import Kpz.Transport.ScalarFloor
import Kpz.Transport.ScalarInterval
import Kpz.Transport.ScalarWeak
import Kpz.Transport.ScalarComparison

/-! # The normalized scalar counterexample on a fixed momentum neighborhood -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace Kpz.Transport.Scalar

open Kpz.ZeroMomentum

structure Regular (k : ℝ) : Prop where
  params : Parameters (xAt k) (yAt k)
  d_pos : 0 < Dk k
  d_small : Dk k ≤ 1/5
  x_small : xAt k^2 ≤ 1/10
  y_large : 2 ≤ yAt k
  amp_lower : 3/5 ≤ amplitude (xAt k) (yAt k)
  log_pos : 0 < logScale k

theorem regular_neighborhood : ∃ r > (0:ℝ), ∀ k ∈ Icc (-r) r, k ≠ 0 → Regular k := by
  have ht : ∀ᶠ k in 𝓝[≠] 0, Regular k := by
    have hd := (tendsto_nhdsWithin_iff.mp Dk_tendsto_pos).1
    have hx := (rootD_tendsto.comp logScale_tendsto).pow 2
    have ha := amplitude_tendsto.comp logScale_tendsto
    filter_upwards [parameters_at,Dk_tendsto_pos.eventually self_mem_nhdsWithin,
      hd.eventually_le_const (by norm_num : (0:ℝ)<1/5),
      hx.eventually_le_const (by norm_num : (0:ℝ)^2<1/10),
      (rootL_tendsto.comp logScale_tendsto).eventually_ge_atTop 2,
      ha.eventually_const_le (by norm_num : (3/5:ℝ)<2/3),logScale_tendsto.eventually_gt_atTop 0]
      with k hp hd hx' hx2 hy ha ht
    exact ⟨hp,hd,hx',hx2,hy,ha,ht⟩
  obtain ⟨δ,hδ,hset⟩ := Metric.mem_nhdsWithin_iff.mp ht
  refine ⟨δ/2,by positivity,?_⟩
  intro k hk hne
  apply hset ⟨?_,hne⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero]
  exact (abs_le.mpr hk).trans_lt (by linarith)

lemma I_S_continuous {r : ℝ} (H : ∀ k ∈ Icc (-r) r, k ≠ 0 → Regular k) (f : ℝ →ᵇ ℝ) :
    ContinuousOn (fun k => ∫ w, f w ∂currentAt k) (Icc (-r) r) ∧
    ContinuousOn (fun k => ∫ w, f w ∂chargeAt k) (Icc (-r) r) := by
  have Hb (k : ℝ) (hk : k ∈ Icc (-r) r) (h0 : k ≠ 0) :
      ContinuousWithinAt (fun k => ∫ w, f w ∂currentAt k) (Icc (-r) r) k ∧
      ContinuousWithinAt (fun k => ∫ w, f w ∂chargeAt k) (Icc (-r) r) k := by
    have h := H k hk h0
    have hl : ContinuousAt logScale k := ((Real.continuousAt_log h.d_pos.ne').comp Dk_continuous.continuousAt).neg
    have hX : ContinuousAt xAt k := by
      unfold xAt rootD; exact Real.continuous_exp.continuousAt.comp (hl.const_mul _)
    have hY : ContinuousAt yAt k := by
      unfold yAt rootL; exact hl.rpow_const (Or.inl h.log_pos.ne')
    have hn : ∀ᶠ z in 𝓝[Icc (-r) r] k, z ≠ 0 :=
      (eventually_ne_nhds h0).filter_mono nhdsWithin_le_nhds
    have hP : ∀ᶠ z in 𝓝[Icc (-r) r] k, Parameters (xAt z) (yAt z) := by
      filter_upwards [hn,self_mem_nhdsWithin] with z hz hz'; exact (H z hz' hz).params
    have hi := tendsto_I hX.continuousWithinAt hY.continuousWithinAt h.params hP f
    have hs := tendsto_S hX.continuousWithinAt hY.continuousWithinAt h.params hP f
    constructor
    · change Tendsto _ _ (𝓝 (∫ w, f w ∂currentAt k))
      rw [show currentAt k = I (xAt k) (yAt k) from if_neg h0]
      exact hi.congr' (hn.mono fun z hz => by simp [currentAt,hz])
    · change Tendsto _ _ (𝓝 (∫ w, f w ∂chargeAt k))
      rw [show chargeAt k = S (xAt k) (yAt k) from if_neg h0]
      exact hs.congr' (hn.mono fun z hz => by simp [chargeAt,hz])
  constructor <;> intro k hk
  · rcases eq_or_ne k 0 with rfl | hk'
    · exact (show ContinuousAt (fun k => ∫ w, f w ∂currentAt k) 0 by
        change Tendsto _ _ (𝓝 (∫ w, f w ∂currentAt 0)); rw [currentAt_zero]; exact current_weak_zero f).continuousWithinAt
    · exact (Hb k hk hk').1
  · rcases eq_or_ne k 0 with rfl | hk'
    · exact (show ContinuousAt (fun k => ∫ w, f w ∂chargeAt k) 0 by
        change Tendsto _ _ (𝓝 (∫ w, f w ∂chargeAt 0)); rw [chargeAt_zero,integral_dirac]; exact charge_weak_zero f).continuousWithinAt
    · exact (Hb k hk hk').2

structure ScalarData (k : ℝ) : Prop where
  probability : chargeAt k univ = 1
  symmetric : (chargeAt k).map (fun w => -w) = chargeAt k
  current_mass : currentAt k univ = 2
  current_support : currentAt k (Icc (-1) 1)ᶜ = 0
  no_atom : k ≠ 0 → currentAt k {0} = 0
  ward : (chargeAt k).withDensity (fun w => ENNReal.ofReal (w^2)) = ENNReal.ofReal ((Dk k)^2) • currentAt k
  first_moment : k ≠ 0 → 16*(Dk k)^(3/2:ℝ) ≤ ∫ w, |w| ∂chargeAt k
  rapidity_floor : ∀ (d s u : ℝ), 0 ≤ d → 1 ≤ s → realFloor d s u (Dk k) ≤ 16*(Dk k)^(3/2:ℝ)
  current_bound : ∀ v : ℝ, 0 < v → v ≤ 1 →
    currentAt k (Icc (-v) v) ≤ ENNReal.ofReal (86*v^(2/3:ℝ)*(1-Real.log v))
  gap : k ≠ 0 → chargeAt k {w | Dk k^(3/2:ℝ)/logScale k < |w| ∧ |w| < Dk k^(3/2:ℝ)*logScale k} = 0
  common : (currentAt k).restrict (Icc (-(Dk k)) (Dk k))ᶜ = zeroCurrent.restrict (Icc (-(Dk k)) (Dk k))ᶜ
  fourier : ∀ t : ℝ, ‖charFun (currentAt k) t - charFun zeroCurrent t‖ ≤ 4*(Dk k)^(5/3:ℝ)*|t|
  kernel : ∀ t : ℝ, |(∫ w, kernT t w ∂currentAt k) - ∫ w, kernT t w ∂zeroCurrent| ≤ (Dk k)^(8/3:ℝ)*t^4/3

theorem data_zero : ScalarData 0 := by
  have hD : Dk 0 = 0 := by simp [Dk]
  refine ⟨by simp [chargeAt_zero],by simp [chargeAt_zero,Measure.map_dirac],by rw [currentAt_zero,zeroCurrent_univ],
    by rw [currentAt_zero]; exact zeroCurrent_supported,by simp,?_,by simp,?_,?_,by simp,by rw [currentAt_zero],?_,?_⟩
  · simp [chargeAt_zero,dirac_withDensity,hD]
  · intro d s u hd hs; simp [hD,realFloor]
  · intro v hv hv1
    rw [currentAt_zero,zeroCurrent_ball hv hv1]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [Real.rpow_nonneg hv.le (2/3:ℝ),mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hv.le (2/3:ℝ))
      (Real.log_nonpos hv.le hv1)]
  · intro t; simp [currentAt_zero,hD]
  · intro t; simp [currentAt_zero,hD]

theorem data_of_regular {k : ℝ} (hk : k ≠ 0) (h : Regular k) : ScalarData k := by
  let x := xAt k
  let y := yAt k
  have hp : Parameters x y := h.params
  have hx := hp.x_pos
  have hd : Dk k = x^6 := (xAt_six h.d_pos).symm
  have he : (Dk k)^(3/2:ℝ) = x^9 := (xAt_nine h.d_pos).symm
  have hL : y^3 = logScale k := rootL_cube h.log_pos.le
  have hLc : y^3 ≤ -6*Real.log x := by
    rw [hL]; dsimp [x,xAt,rootD]; rw [Real.log_exp]; linarith
  have hI : currentAt k = I x y := if_neg hk
  have hS : chargeAt k = S x y := if_neg hk
  have hid (p : ℝ) (n : ℕ) (heq : 6*p = n) : (Dk k)^p = x^n := by
    rw [hd,← Real.rpow_natCast_mul hx.le]
    norm_num only [Nat.cast_ofNat] at *
    rw [heq,Real.rpow_natCast]
  refine ⟨by rw [hS,S_univ hp],by rw [hS]; exact S_invariant _ _,by rw [hI,I_univ hp],by rw [hI]; exact I_supported hp,
    fun _ => hI ▸ current_no_atom hp,by rw [hS,hI,hd]; exact model_ward hp,?_,?_,?_,?_,?_,?_,?_⟩
  · intro _
    rw [hS,he]
    have : IsFiniteMeasure (S x y) := ⟨by rw [S_univ hp]; norm_num⟩
    have hm := first_moment_floor hp
    have eqm : moment 1 (S x y) = ENNReal.ofReal (∫ w, |w| ∂S x y) := by
      simp only [moment,Real.rpow_one]
      exact (ofReal_integral_eq_lintegral_ofReal (integrable_abs_of_ward (I_univ hp) (model_ward hp))
        (ae_of_all _ abs_nonneg)).symm
    rw [eqm] at hm
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg abs_nonneg)).mp hm
  · intro d s u hd' hs; rw [he,hd]; exact real_floor_upper hd' hs u x hx.le hp.x_le
  · intro v hv hv1; rw [hI]; exact current_ball hp h.y_large hv hv1 hLc
  · intro _; rw [hS,he,← hL]; exact moving_gap hp
  · rw [hI,hd]; exact equal_off_core hp
  · intro t; rw [hI,hid (5/3) 10 (by norm_num)]; exact charFun_comparison hp t
  · intro t; rw [hI,hid (8/3) 16 (by norm_num)]; exact kern_comparison hp t

end Kpz.Transport.Scalar
