module

public import Mbl.Heisenberg.Interpretation.ThermalLimits

/-!
# Consequences for diffusion, wall measurements and thermal correlations

The transport bounds apply at each observation time. For the thermal
experiment, the weight of the triangular average never exceeds 2/T, so
the measured memory also controls the unweighted absolute integral.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open MeasureTheory Filter Real Mbl.Counting
open scoped Topology

variable {W β ζ : ℝ}

/-- The second moment divided by time vanishes at large positive times. -/
theorem SpreadingBound.diffusion_limit (h : SpreadingBound W ζ) (hz : ζ < 1) :
    Tendsto (fun t : ℝ => secondMoment W t / t) atTop (𝓝 0) := by
  have hr : Tendsto (fun t : ℝ => 1/t + 1) atTop (𝓝 (0+1)) :=
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_id).add_const 1
  have ht := (h.sublinear hz).mul hr
  rw [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [abs_of_pos ht]
  field_simp

private lemma wall_scale {K : ℝ} (hK : 0 < K) (hz : 4*ζ < 1/2) :
    ∀ᶠ L : ℝ in atTop, ∀ t : ℝ, |t| ≤ L^4 → K*(1+|t|)^ζ ≤ √L/2 := by
  let p := max ζ 0
  have hp : 0 ≤ p := le_max_right _ _
  have hd : 0 < 1/2-4*p := by
    unfold p
    rcases le_total ζ 0 with h|h
    · rw [max_eq_right h]
      norm_num
    rw [max_eq_left h]
    linarith
  filter_upwards [eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop hd).eventually
    (eventually_ge_atTop (2*K*2^p))] with L hL h t ht
  have hL' := zero_lt_one.trans_le hL
  have hu : 1+|t| ≤ 2*L^4 := by linarith [one_le_pow₀ hL (n := 4)]
  have hb := (rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (abs_nonneg t))
    (show ζ ≤ p from le_max_left _ _)).trans (rpow_le_rpow (by positivity) hu hp)
  refine (mul_le_mul_of_nonneg_left hb hK.le).trans ?_
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity),sqrt_eq_rpow,
    ← rpow_natCast_mul hL'.le]
  rw [rpow_sub hL',le_div_iff₀ (by positivity)] at h
  norm_num
  linarith

/-- The same threshold works for every chain through the cut and every
single observation time up to L⁴. -/
theorem WallControl.polynomial (h : WallControl W ζ) (hz : 4*ζ < 1/2) (x : ℤ) :
    ∀ᵐ ω ∂disorder, ∀ᶠ L : ℝ in atTop, ∀ t : ℝ, |t| ≤ L^4 →
      (∀ c d : ℤ, c ≤ x → x+1 ≤ d →
        wallTail (Finset.Icc c d) W ω x t (√L) ≤ exp (-(√L)/2)) ∧
      lineWallTail W ω x t (√L) ≤ exp (-(√L)/2) := by
  obtain ⟨K,hK,hw⟩ := h x
  filter_upwards [hw] with ω hω
  filter_upwards [wall_scale (hK.2.1 ω) hz] with L hL t ht
  let a := K ω * (1+|t|)^ζ
  have ha : a ≤ √L/2 := hL t ht
  have hh : WallBound W ω x t a := hω t
  have hb := hh (√L-a) (by linarith [sqrt_nonneg L])
  rw [add_sub_cancel] at hb
  have he : exp (-(√L-a)) ≤ exp (-(√L)/2) := exp_le_exp.mpr (by linarith)
  exact ⟨fun c d hc hd => (hb.1 c d hc hd).trans he,hb.2.trans he⟩

private lemma abs_integral {f : ℝ → ℝ} (hf : Continuous f) {T : ℝ} (hT : 0 < T) :
    T * triangular f T ≤ 2 * ∫ t in (0:ℝ)..T, |f t| := by
  rw [triangular,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hT.le
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
  intro t ht
  have hn := sub_nonneg.mpr ht.2
  have hu : T * (2*(T-t)/T^2) ≤ 2 := by
    field_simp
    linarith [ht.1]
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_left (le_abs_self (f t)) (by positivity)).trans
    (mul_le_mul_of_nonneg_right hu (abs_nonneg _))

/-- The absolute value of the real connected correlation suffices. -/
theorem MemoryBound.integral (h : MemoryBound W β ζ) :
    ∀ᵐ ω ∂disorder, ∃ B : ℝ, 0 < B ∧ ∀ T : ℝ, 1 ≤ T →
      B*T^(1-ζ)/2 ≤ ∫ t in (0:ℝ)..T, |thermalCorr W ω β t| := by
  filter_upwards [h,fields_bounded] with ω hω hb
  obtain ⟨B,hB,hm⟩ := hω
  refine ⟨B,hB,fun T hT => ?_⟩
  have ht := zero_lt_one.trans_le hT
  have hi := (mul_le_mul_of_nonneg_left (hm T hT) ht.le).trans
    (abs_integral (thermalCorr_continuous W β zero_le_one hb) ht)
  rw [sub_eq_add_neg,rpow_add ht,rpow_one]
  linarith

/-- For an exponent below one the autocorrelation fails to be
absolutely integrable on every positive time tail. -/
theorem MemoryBound.not_integrable (h : MemoryBound W β ζ) (hz : ζ < 1) :
    ∀ᵐ ω ∂disorder, ∀ a : ℝ, ¬ IntegrableOn (thermalCorr W ω β) (Set.Ioi a) := by
  filter_upwards [h.integral,fields_bounded] with ω hω hb a ha
  have hc := thermalCorr_continuous W β zero_le_one hb
  have hi : IntegrableOn (thermalCorr W ω β) (Set.Ioi 0) :=
    ((hc.integrableOn_Icc (a := 0) (b := a)).union ha).mono_set fun t ht =>
      (le_or_gt t a).elim (fun ht' => Or.inl ⟨(Set.mem_Ioi.mp ht).le,ht'⟩) Or.inr
  obtain ⟨B,hB,hm⟩ := hω
  have hd := (tendsto_rpow_atTop (sub_pos.mpr hz)).const_mul_atTop hB
  obtain ⟨T,hT,hu⟩ := ((eventually_ge_atTop (1:ℝ)).and (hd.eventually
    (eventually_gt_atTop (2 * ∫ t in Set.Ioi 0, |thermalCorr W ω β t|)))).exists
  have hlow := hm T hT
  rw [intervalIntegral.integral_of_le (zero_le_one.trans hT)] at hlow
  have hhigh := hlow.trans (setIntegral_mono_set hi.abs (Eventually.of_forall fun _ => abs_nonneg _)
    (Eventually.of_forall fun _ hh => hh.1))
  linarith

/-- No power strictly faster than the memory exponent bounds the
absolute autocorrelation at all sufficiently late times. -/
theorem MemoryBound.not_isBigO (h : MemoryBound W β ζ) (hz : ζ < 1) :
    ∀ᵐ ω ∂disorder, ∀ a : ℝ, ζ < a →
      ¬ Asymptotics.IsBigO atTop (thermalCorr W ω β) (fun t : ℝ => t^(-a)) := by
  filter_upwards [h.integral,fields_bounded] with ω hω hb a ha ho
  obtain ⟨B,hB,hm⟩ := hω
  obtain ⟨p,hp,hp'⟩ := exists_between (lt_min ha hz)
  obtain ⟨hpa,hp₁⟩ := lt_min_iff.mp hp'
  obtain ⟨C,hC,hc⟩ := ho.exists_pos
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_ge_atTop (1:ℝ)).and hc.bound)
  have hN' := (hN N le_rfl).1
  let M := ∫ t in (0:ℝ)..N, |thermalCorr W ω β t|
  have hM : 0 ≤ M := intervalIntegral.integral_nonneg (zero_le_one.trans hN')
    (fun _ _ => abs_nonneg _)
  have hd := (tendsto_rpow_atTop (sub_pos.mpr hp)).const_mul_atTop hB
  obtain ⟨T,hT,hu⟩ := ((eventually_ge_atTop N).and
    (hd.eventually (eventually_gt_atTop (2*(M+C/(1-p)))))).exists
  have hT' := hN'.trans hT
  have ht := zero_lt_one.trans_le hT'
  have hi := (thermalCorr_continuous W β zero_le_one hb).abs
  have he : -1 < -p := by linarith
  have hi' := intervalIntegral.integral_mono_on hT (hi.intervalIntegrable _ _)
    ((intervalIntegral.intervalIntegrable_rpow' he).const_mul C) (fun t htn => by
      obtain ⟨ht₁,hf⟩ := hN t htn.1
      rw [norm_eq_abs,norm_eq_abs,abs_of_nonneg (rpow_nonneg (zero_le_one.trans ht₁) _)] at hf
      exact hf.trans (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le ht₁ (neg_le_neg hpa.le)) hC.le))
  rw [intervalIntegral.integral_const_mul,integral_rpow (.inl he),neg_add_eq_sub] at hi'
  have hup : (∫ t in N..T, |thermalCorr W ω β t|) ≤ C/(1-p)*T^(1-p) := by
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact hi'.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (sub_le_self _ (rpow_nonneg (zero_le_one.trans hN') _)) (sub_nonneg.mpr hp₁.le)) hC.le)
  have hlow := hm T hT'
  rw [←intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable 0 N) (hi.intervalIntegrable N T)] at hlow
  have hl := hlow.trans (add_le_add (le_mul_of_one_le_right hM
    (one_le_rpow hT' (sub_nonneg.mpr hp₁.le))) hup)
  rw [show 1-ζ = p-ζ+(1-p) by ring,rpow_add ht] at hl
  linarith [mul_lt_mul_of_pos_right hu (rpow_pos_of_pos ht (1-p))]

end Mbl.Heisenberg

