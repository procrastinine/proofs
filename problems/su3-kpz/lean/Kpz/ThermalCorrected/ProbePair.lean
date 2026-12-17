import Kpz.ThermalCorrected.ProbeShift

/-!
# A finite-time estimate of the current pairing

The equation for a transported spin bounds its pairing with the
current by two time integrals. Iterating the estimate down to time
zero gives the desired power whenever the two integrated currents
satisfy the same growth law.
-/

noncomputable section
open MeasureTheory Filter Set Kpz.ThermalCurrent
open scoped Topology InnerProductSpace ENNReal

namespace Kpz.ThermalTransport

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : ℝ → H →L[ℂ] H} {P : Set ℝ → H →L[ℂ] H}

namespace timeSum

variable (hv : Inputs.UGroup V)

/-- Cost of summing the pairings over the shorter times. -/
def shortCost (C a : ℝ) := C^2 / (2^(1-2*a)-1)

theorem shortCost_pos {C a : ℝ} (hC : 0 < C) (ha : a < 1/2) :
    0 < shortCost C a := by
  have : (0:ℝ) < 2^(1-2*a)-1 := sub_pos.mpr
    (Real.one_lt_rpow (by norm_num) (by linarith))
  unfold shortCost
  positivity

include hv

private lemma at_zero (x b : H) :
    Tendsto (fun t : ℝ => ‖⟪timeSum V t x,b⟫_ℂ‖/t) (𝓝[>] 0) (𝓝 ‖⟪x,b⟫_ℂ‖) := by
  have hd : HasDerivAt (fun t : ℝ => timeSum V t x) (V 0 x) 0 :=
    intervalIntegral.integral_hasDerivAt_right ((hv.cont x).intervalIntegrable _ _)
      ((hv.cont x).stronglyMeasurableAtFilter _ _) (hv.cont x).continuousAt
  rw [hv.zero,one_apply_eq_self] at hd
  have ht := hd.tendsto_slope_zero_right
  have hz : timeSum V 0 x = 0 := by simp [timeSum]
  have he := ((ht.inner (𝕜:=ℂ) (tendsto_const_nhds (x := b)))).norm
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h : 0 < t := ht
  simp only [hz,zero_add,sub_zero]
  rw [← Complex.coe_smul,inner_smul_left,norm_mul,Complex.conj_ofReal,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr h),div_eq_inv_mul]

theorem pairing {C a T : ℝ} {b y : H}
    (hy : ∀ t, HasDerivAt (fun u => V u b) (V t y) t)
    (x : H) (hC : 0 < C) (ha : a < 1/2) (hT : 0 < T)
    (hx : ∀ t : ℝ, 0 < t → t ≤ T → ‖timeSum V t x‖ ≤ C*t^(1-a))
    (hy' : ∀ t : ℝ, 0 < t → t ≤ T → ‖timeSum V t y‖ ≤ C*t^(1-a)) :
    ‖⟪x,b⟫_ℂ‖ ≤ ‖timeSum V T x‖*‖b‖/T + shortCost C a*T^(1-2*a) := by
  let f (u : ℝ) := ‖⟪timeSum V u x,b⟫_ℂ‖/u
  let F (u : ℝ) := f u + shortCost C a*u^(1-2*a)
  have he : shortCost C a*(2^(1-2*a)-1) = C^2 :=
    div_mul_cancel₀ _ (sub_pos.mpr
      (Real.one_lt_rpow (by norm_num) (by linarith))).ne'
  have step (t : ℝ) (ht : 0 < t) (h : t ≤ T) : F t ≤ F (2*t) := by
    have hu := norm_le_norm_sub_add (2*⟪timeSum V t x,b⟫_ℂ) ⟪timeSum V (2*t) x,b⟫_ℂ
    rw [paired hv hy x t,norm_mul,Complex.norm_ofNat] at hu
    have hh := norm_inner_le_norm (𝕜:=ℂ) (V t (timeSum V t x)) (timeSum V t y)
    rw [hv.norm_map] at hh
    have hh' := hh.trans (mul_le_mul (hx t ht h) (hy' t ht h) (norm_nonneg _)
      (by positivity))
    rw [mul_mul_mul_comm,← Real.rpow_add ht,← sq,show 1-a+(1-a)=1-2*a+1 by ring,
      Real.rpow_add_one ht.ne'] at hh'
    unfold F f
    rw [Real.mul_rpow (by norm_num) ht.le]
    field_simp
    rw [mul_comm t (2:ℝ)]
    linarith [congrArg (fun c => c*t^(1-2*a)*t) he, show 0 ≤ C^2*t^(1-2*a)*t by positivity]
  have round (n : ℕ) : F (T/2^n) ≤ F T := by
    induction n with
    | zero => simp
    | succ n ih =>
      refine (step _ (by positivity) (div_le_self hT.le (one_le_pow₀ (by norm_num)))).trans ?_
      rw [pow_succ,show (2:ℝ)*(T/(2^n*2))=T/2^n by ring]
      exact ih
  have hn : Tendsto (fun n : ℕ => T/2^n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (2:ℝ)>1))),
      (Eventually.of_forall fun n => (by positivity : 0 < T/2^n))⟩
  have hl : Tendsto F (𝓝[>] 0) (𝓝 ‖⟪x,b⟫_ℂ‖) := by
    have hp := (continuousAt_id.rpow_const (Or.inr (by linarith : 0 ≤ 1-2*a))
      (x:=(0:ℝ))).continuousWithinAt (s:=Ioi (0:ℝ))
    simpa only [F,f,id_eq,Real.zero_rpow (by linarith : 1-2*a ≠ 0),mul_zero,add_zero] using
      (at_zero hv x b).add ((show Tendsto _ _ _ from hp).const_mul (shortCost C a))
  exact (le_of_tendsto (hl.comp hn) (Eventually.of_forall round)).trans
    (add_le_add (div_le_div_of_nonneg_right (norm_inner_le_norm _ _) hT.le) le_rfl)

end timeSum

end Kpz.ThermalTransport
