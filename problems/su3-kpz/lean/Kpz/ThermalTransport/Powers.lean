import Kpz.ThermalTransport.Arcs

/-!
# Logarithmic exponents with arbitrarily small losses

An estimate with a different constant for each exponent loss still determines
the logarithmic limit. The frequency and momentum estimates approach zero,
whereas the moment in space is observed at large positive times.
-/

noncomputable section

open Filter Real
open scoped Topology

namespace Kpz.ThermalTransport

variable {ι : Type*} {F : Filter ι} {x f : ι → ℝ} {p : ℝ}

/-- Extract a growth exponent on any scale tending to infinity. -/
theorem log_limit_atTop (hx : Tendsto x F atTop)
    (hl : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in F, c * x i ^ (p-ε) ≤ f i)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in F, f i ≤ C * x i ^ (p+ε)) :
    Tendsto (fun i => Real.log (f i) / Real.log (x i)) F (𝓝 p) := by
  have hc (c b : ℝ) : Tendsto (fun i => Real.log c / Real.log (x i) + b) F (𝓝 b) := by
    have h : Tendsto (fun i => Real.log c / Real.log (x i)) F (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hx)
    simpa using h.add_const b
  have hlog (c b y : ℝ) (hc : 0 < c) (hy : 1 < y) :
      Real.log (c * y^b) / Real.log y = Real.log c / Real.log y + b := by
    have hy0 := zero_lt_one.trans hy
    rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos hy0 b).ne',
      Real.log_rpow hy0, add_div, mul_div_cancel_right₀ _ (Real.log_pos hy).ne']
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · let ε := (p-a)/2
    obtain ⟨c,hc',h⟩ := hl ε (by dsimp [ε]; linarith)
    filter_upwards [h,hx.eventually_gt_atTop 1,
      (hc c (p-ε)).eventually (lt_mem_nhds (by dsimp [ε]; linarith : a < p-ε))] with i hi hi1 ha'
    apply ha'.trans_le
    rw [← hlog _ _ _ hc' hi1]
    exact div_le_div_of_nonneg_right (log_le_log
      (mul_pos hc' (rpow_pos_of_pos (zero_lt_one.trans hi1) _)) hi) (log_pos hi1).le
  · let ε := (b-p)/2
    obtain ⟨C,hC,h⟩ := hu ε (by dsimp [ε]; linarith)
    obtain ⟨c,hc',hl'⟩ := hl 1 one_pos
    filter_upwards [h,hl',hx.eventually_gt_atTop 1,
      (hc C (p+ε)).eventually (gt_mem_nhds (by dsimp [ε]; linarith : p+ε < b))] with i hi hli hi1 hb'
    apply lt_of_le_of_lt _ hb'
    rw [← hlog _ _ _ hC hi1]
    have hf := (mul_pos hc' (rpow_pos_of_pos (zero_lt_one.trans hi1) _)).trans_le hli
    exact div_le_div_of_nonneg_right (log_le_log hf hi) (log_pos hi1).le

/-- Extract a decay exponent along a positive scale approaching zero. -/
theorem log_limit_atZero (hx : Tendsto x F (𝓝[>] 0))
    (hl : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in F, c * x i ^ (p+ε) ≤ f i)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in F, f i ≤ C * x i ^ (p-ε)) :
    Tendsto (fun i => Real.log (f i) / Real.log (x i)) F (𝓝 p) := by
  have hx' : Tendsto (fun i => (x i)⁻¹) F atTop := tendsto_inv_nhdsGT_zero.comp hx
  have hpos : ∀ᶠ i in F, 0 < x i := hx.eventually self_mem_nhdsWithin
  suffices h : Tendsto (fun i => Real.log (f i) / Real.log ((x i)⁻¹)) F (𝓝 (-p)) by
    simpa [Real.log_inv, div_neg] using h.neg
  apply log_limit_atTop hx'
  · intro ε he
    obtain ⟨c,hc,h⟩ := hl ε he
    refine ⟨c,hc,?_⟩
    filter_upwards [h,hpos] with i hi hp
    rw [Real.inv_rpow hp.le, ← Real.rpow_neg hp.le, show -(-p-ε) = p+ε by ring]
    exact hi
  · intro ε he
    obtain ⟨C,hC,h⟩ := hu ε he
    refine ⟨C,hC,?_⟩
    filter_upwards [h,hpos] with i hi hp
    rw [Real.inv_rpow hp.le, ← Real.rpow_neg hp.le, show -(-p+ε) = p-ε by ring]
    exact hi

/-- The current exponent in un:eq:laws follows at momentum zero alone. -/
theorem Arcs.current_log_limit {Ψ : ℝ → ℝ → ℝ} (h : Arcs Ψ) :
    Tendsto (fun w => Real.log (Ψ 0 w) / Real.log w) (𝓝[>] (0:ℝ)) (𝓝 (2 / 3)) := by
  apply log_limit_atZero (x := id) tendsto_id
  · intro ε he
    obtain ⟨c,w₀,hc,h₀,hL⟩ := h.lower (ε/2) (by linarith)
    refine ⟨c,hc,?_⟩
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds h₀)] with w hw hw'
    have hw0 : 0 < w := hw
    have hh := hL 0 w hw0 hw'.le (by rw [abs_zero]; positivity)
    rwa [show 2/3+2*(ε/2)=2/3+ε by ring] at hh
  · intro ε he
    obtain ⟨C,w₀,hC,h₀,hU⟩ := h.upper ε he
    refine ⟨C,hC,?_⟩
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds h₀)] with w hw hw'
    exact hU 0 w hw hw'.le

end Kpz.ThermalTransport
