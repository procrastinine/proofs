import Kpz.Transport.MomentumLayer
import Kpz.Transport.MomentsWindow
import Kpz.Main

/-! # A constant critical current bound forces a positive charge fraction -/

noncomputable section
open Real Matrix MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Kpz.Transport

open Kpz.Fibre Kpz.Rows Kpz.Setting

def fractionWindow (θ A ε : ℝ) := {w : ℝ | θ*ε ≤ |w| ∧ |w| ≤ A*ε}

lemma tail_first_le_clipped {I S : Measure ℝ} [IsFiniteMeasure I] {D h : ℝ} (hh : 0 < h)
    (hw : S.withDensity (fun w => ENNReal.ofReal (w^2)) = ENNReal.ofReal (D^2) • I) :
    ∫ w in {w : ℝ | h < |w|}, |w| ∂S ≤ D^2 * clippedCurrent I h := by
  let B := {w : ℝ | h < |w|}
  have hB : MeasurableSet B := measurableSet_lt measurable_const measurable_abs
  have hmul : (∫ w in B, |w| ∂S) = ∫ w in B, |w|⁻¹ ∂(S.withDensity (fun w => ENNReal.ofReal (w^2))) := by
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ hB]
    apply setIntegral_congr_fun hB
    intro w hwm
    have hw' : 0 < |w| := hh.trans hwm
    change |w| = (ENNReal.ofReal (w^2)).toReal * |w|⁻¹
    rw [ENNReal.toReal_ofReal (sq_nonneg _),← sq_abs]
    field_simp
  change (∫ w in B, |w| ∂S) ≤ _
  rw [hmul,hw,Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  calc (∫ w in B, |w|⁻¹ ∂I) = ∫ w in B, clippedInv h w ∂I := by
         apply setIntegral_congr_fun hB; intro w hw; change |w|⁻¹ = (max h |w|)⁻¹; rw [max_eq_right (show h ≤ |w| from le_of_lt hw)]
       _ ≤ _ := setIntegral_le_integral (integrable_clippedInv I hh) (ae_of_all _ (clippedInv_nonneg _))

lemma first_moment_window_budget (S : Measure ℝ) [IsProbabilityMeasure S]
    (hint : Integrable (fun w : ℝ => |w|) S) {θ A ε : ℝ} (hθ : 0 ≤ θ) (hA : 0 ≤ A) (hε : 0 ≤ ε) :
    (∫ w, |w| ∂S) ≤ θ*ε + (A*ε)*S.real (fractionWindow θ A ε) + ∫ w in {w : ℝ | A*ε < |w|}, |w| ∂S := by
  let B := fractionWindow θ A ε
  let T := {w : ℝ | A*ε < |w|}
  have hB : MeasurableSet B := (measurableSet_le measurable_const measurable_abs).inter
    (measurableSet_le measurable_abs measurable_const)
  have hT : MeasurableSet T := measurableSet_lt measurable_const measurable_abs
  have h1 : Integrable (fun w : ℝ => θ*ε + B.indicator (fun _ : ℝ => A*ε) w) S :=
    (integrable_const _).add ((integrable_const _).indicator hB)
  have h2 := hint.indicator hT
  have H := integral_mono hint (h1.add h2) (fun w => by
    change |w| ≤ θ*ε + B.indicator (fun _ : ℝ => A*ε) w + T.indicator (fun z : ℝ => |z|) w
    by_cases hw : w ∈ T
    · rw [indicator_of_mem hw]
      have := Set.indicator_nonneg (s := B) (f := fun _ : ℝ => A*ε) (fun _ _ => mul_nonneg hA hε) w
      linarith [mul_nonneg hθ hε]
    · rw [indicator_of_notMem hw,add_zero]
      by_cases hw' : w ∈ B
      · rw [indicator_of_mem hw']; exact le_add_of_nonneg_left (mul_nonneg hθ hε) |>.trans' hw'.2
      · rw [indicator_of_notMem hw',add_zero]
        have hb : |w| ≤ A*ε := le_of_not_gt hw
        exact le_of_lt (lt_of_not_ge (fun H => hw' ⟨H,hb⟩)))
  simp only [Pi.add_apply] at H
  rw [integral_add h1 h2,integral_add (integrable_const _) ((integrable_const _).indicator hB),
    integral_indicator_const _ hB,integral_indicator hT,integral_const,smul_eq_mul,smul_eq_mul] at H
  simpa [B,T,mul_comm] using H

/-- A tail first-moment budget and a first-moment floor put charge mass into a fixed window. -/
theorem fraction_of_first_tail (S : Measure ℝ) [IsProbabilityMeasure S]
    (hint : Integrable (fun w : ℝ => |w|) S) {b θ A ε : ℝ} (hθ : 0 ≤ θ) (hA : 0 < A) (hε : 0 < ε)
    (hfloor : (3*b/4)*ε ≤ m1 S) (htail : ∫ w in {w : ℝ | A*ε < |w|}, |w| ∂S ≤ (b/2)*ε) :
    (b/4-θ)/A ≤ S.real (fractionWindow θ A ε) := by
  have H := first_moment_window_budget S hint hθ hA.le hε.le
  unfold m1 at hfloor
  apply (div_le_iff₀ hA).mpr
  apply (mul_le_mul_iff_left₀ hε).mp
  nlinarith

lemma normalized_floor_eventually {d : ℕ} [NeZero d] (hd : 2 ≤ d) (q : Matrix (Fin d) (Fin d) ℂ)
    (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) :
    ∀ᶠ k in 𝓝[≠] 0, (3*bd d/4)*freqScale k ≤ m1 (Sk q k) := by
  let E := 10*sqrt 2/((d:ℝ)+1)
  have hb : 0 < bd d := by unfold bd; positivity
  have hsmall : Tendsto (fun k => E*sqrt (Dk k)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((continuous_sqrt.tendsto 0).comp Dk_tendsto_zero).const_mul E
  filter_upwards [eventually_Dk_pos,Dk_tendsto_zero.eventually_le_const (by norm_num : (0:ℝ)<1/400),
    hsmall.eventually_le_const (show (0:ℝ)<bd d/4 by positivity)] with k hk hk' hE
  obtain ⟨s,hs,u,hu⟩ := floorRHS_lower d k hk hk'
  have H := hu.trans (Kpz.Main.floor_exact hd q hH h0 htr k s u hs)
  change bd d*(sqrt (Dk k))^3-E*(Dk k)^2 ≤ _ at H
  have he : sqrt (Dk k)^3 = freqScale k := by
    rw [sqrt_eq_rpow,← Real.rpow_mul_natCast hk.le]; norm_num [freqScale]
  rw [← he]
  have hs2 := Real.sq_sqrt hk.le
  have hs4 : (sqrt (Dk k))^4 = (Dk k)^2 := calc _ = (sqrt (Dk k)^2)^2 := by ring
                                                     _ = _ := by rw [hs2]
  rw [← hs4] at H
  nlinarith [mul_le_mul_of_nonneg_right hE (show 0 ≤ (sqrt (Dk k))^3 by positivity)]

/-- A constant upper bound at the critical exponent, even restricted to
`A₀ ε ≤ v ≤ v₀`, forces a fixed positive fraction of the physical charge onto that scale. -/
theorem positive_fraction_of_critical_current {d : ℕ} [NeZero d] (hd : 2 ≤ d) (q : Matrix (Fin d) (Fin d) ℂ)
    (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) {C A₀ v₀ : ℝ}
    (hC : 0 ≤ C) (hv : 0 < v₀)
    (H : ∀ᶠ k in 𝓝[≠] 0, ∀ v : ℝ, A₀*freqScale k ≤ v → v ≤ v₀ → psi (Ik q k) v ≤ C*v^(2/3:ℝ)) :
    ∃ θ A c : ℝ, 0 < θ ∧ θ < A ∧ 0 < c ∧
      ∀ᶠ k in 𝓝[≠] 0, c ≤ (Sk q k).real (fractionWindow θ A (freqScale k)) := by
  let b := bd d
  have hb : 0 < b := by dsimp [b,bd]; positivity
  let R := max (1+b+|A₀|) (12*C/b)
  let A := R^3
  have hR1 : 1 ≤ R := (by linarith [abs_nonneg A₀] : (1:ℝ) ≤ 1+b+|A₀|).trans (le_max_left _ _)
  have hR : 0 < R := zero_lt_one.trans_le hR1
  have hRA : R ≤ A := by dsimp [A]; exact le_self_pow₀ hR1 (by decide)
  have hA : 0 < A := hR.trans_le hRA
  have hA₀ : A₀ ≤ A := (le_abs_self _).trans ((by linarith : |A₀| ≤ 1+b+|A₀|).trans ((le_max_left ..).trans hRA))
  have hratio : 3*C/R ≤ b/4 := by
    apply (div_le_iff₀ hR).mpr
    have H := (div_le_iff₀ hb).mp (le_max_right (1+b+|A₀|) (12*C/b))
    dsimp [R]; linarith
  have ht : b/8 < A := (by linarith [abs_nonneg A₀] : b/8 < 1+b+|A₀|).trans_le ((le_max_left ..).trans hRA)
  refine ⟨b/8,A,(b/8)/A,by positivity,ht,by positivity,?_⟩
  have hε : Tendsto freqScale (𝓝[≠] 0) (𝓝 0) := by
    change Tendsto (fun k => Dk k^(3/2:ℝ)) _ _
    simpa using Dk_tendsto_zero.rpow_const (p := (3/2:ℝ)) (Or.inr (by norm_num))
  have hK : Tendsto (fun k => (2/v₀)*sqrt (Dk k)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((continuous_sqrt.tendsto 0).comp Dk_tendsto_zero).const_mul (2/v₀)
  obtain ⟨_,_,hc⟩ := exists_concrete_chain hd
  obtain ⟨X,hI,hS,_⟩ := hc q hH h0 htr
  filter_upwards [H, normalized_floor_eventually hd q hH h0 htr,eventually_Dk_pos,
    (hε.const_mul A).eventually_le_const (show A*0 < v₀ by simpa using hv),
    hK.eventually_le_const (show (0:ℝ)<b/4 by positivity)] with k hcur hf hk hεv hKK
  let D := Dk k
  let ε := freqScale k
  let δ := sqrt D
  have hδ : 0 < δ := sqrt_pos.mpr hk
  have hε' : δ^3 = ε := by rw [show δ = sqrt (Dk k) from rfl,sqrt_eq_rpow,← Real.rpow_mul_natCast hk.le]; norm_num [ε,freqScale]
  have hd2 : D^2 = δ^4 := by change (Dk k)^2 = _; rw [show δ^4 = (δ^2)^2 by ring,show δ^2 = Dk k from sq_sqrt hk.le]
  have hεp : 0 < ε := hε' ▸ pow_pos hδ _
  have hh : 0 < A*ε := mul_pos hA hεp
  have hroot : (A*ε)^(1/3:ℝ) = R*δ := by
    rw [← hε',show A*δ^3 = (R*δ)^3 by dsimp [A]; ring,← Real.rpow_natCast_mul (mul_pos hR hδ).le]; norm_num
  have hcur' := clipped_slice_le (Ik q k) hh hεv hC (fun z hz =>
    hcur z ((mul_le_mul_of_nonneg_right hA₀ hεp.le).trans hz.1.le) hz.2)
  have hvb : clippedCurrent (Ik q k) v₀ ≤ 2/v₀ := by
    calc _ ≤ ∫ _ : ℝ, v₀⁻¹ ∂Ik q k := integral_mono (integrable_clippedInv _ hv) (integrable_const _) (clippedInv_le hv)
         _ = _ := by rw [integral_const,smul_eq_mul,measureReal_def,Ik_univ hH h0 htr]; norm_num [div_eq_mul_inv]
  have hw := X.ward k
  rw [hI,hS] at hw
  have htail := tail_first_le_clipped hh hw
  have hb' : ∫ w in {w : ℝ | A*ε < |w|}, |w| ∂Sk q k ≤ b/2*ε := by
    apply htail.trans
    rw [hroot] at hcur'
    calc D^2 * clippedCurrent (Ik q k) (A*ε) ≤ D^2*(3*C/(R*δ)+2/v₀) := by gcongr <;> linarith
         _ = (3*C/R+(2/v₀)*δ)*ε := by rw [← hε',hd2]; field_simp <;> ring
         _ ≤ _ := by apply mul_le_mul_of_nonneg_right _ hεp.le; linarith
  have := (swapBond d).Sk_prob hH h0 htr k
  have h := fraction_of_first_tail (Sk q k) (integrable_abs_of_ward (Ik_univ hH h0 htr k) hw)
    (θ := b/8) (by positivity) hA hεp hf hb'
  convert h using 1; ring

end Kpz.Transport
