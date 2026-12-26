import Kpz.ThermalOrder.TimePowers
import Kpz.ThermalTransport.Laws

/-!
# The current response and time average from spectral bounds

The variance at time T is at most eight times T times the current
response, and the integral of the variance up to T controls the response
from the other side. Thus the spatial bounds for the second moment
also give the growth exponents for these two time averages.
-/

noncomputable section
namespace Kpz.ThermalTransport
open Filter Real MeasureTheory Set
open scoped Topology

variable {X : Spectrum} {Y : Correlation}

theorem UpperArc.quiet (h : UpperArc X.currentMass) : X.Quiet := by
  intro ε A hε _
  obtain ⟨C,w,hC,hw,hu⟩ := h (1/3) (by norm_num)
  have hp : (0:ℝ) < 2/3-1/3 := by norm_num
  have h₀ : Tendsto (fun x : ℝ => C*x^((2:ℝ)/3-1/3)) (𝓝[>] 0) (𝓝 0) := by
    have h₁ : ContinuousAt (fun x : ℝ => C*x^((2:ℝ)/3-1/3)) 0 :=
      continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr hp.le))
    simpa only [ContinuousWithinAt,zero_rpow hp.ne',mul_zero] using h₁.continuousWithinAt (s:=Ioi 0)
  obtain ⟨v,hv,hv'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (h₀.eventually (ge_mem_nhds hε))
  exact ⟨min v w,lt_min hv hw,fun x k hx hx' _ =>
    (hu k x hx (hx'.trans (min_le_right ..))).trans (hv' ⟨hx,hx'.trans (min_le_left ..)⟩)⟩

variable (hf : Y.HasTransform X.S) (hA : Arcs X.currentMass)
  (hc : ∀ t, Continuous fun k => X.variance k t)

include hf hA hc in
theorem Arcs.response_bounds {ε : ℝ} (he : 0 < ε) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ᶠ T : ℝ in atTop,
      l*T^((1:ℝ)/3-ε) ≤ X.diffusivity T ∧ X.diffusivity T ≤ u*T^((1:ℝ)/3+ε) ∧
      l*T^((4:ℝ)/3-ε) ≤ T⁻¹ * (∫ t in (0:ℝ)..T, Y.moment 2 t) ∧
        T⁻¹ * (∫ t in (0:ℝ)..T, Y.moment 2 t) ≤ u*T^((4:ℝ)/3+ε) := by
  obtain ⟨L,hL,hl⟩ := Y.spatial_lower hf hA.lower (p:=2) zero_lt_two le_rfl he
  obtain ⟨U,hU,hu⟩ := Y.spatial_upper hf hA.upper (p:=2) zero_lt_two le_rfl (half_pos he)
  rw [show (2:ℝ)-(2/3+ε)*(3-2) = 4/3-ε by ring] at hl
  rw [show ((2:ℝ)/3+ε/2)*2 = 4/3+ε by ring] at hu
  obtain ⟨c,hc₀,hmean⟩ := variance_lower
  have ha := X.diffusivity_nonneg (T:=1) one_pos
  let V := U+8*X.diffusivity 1
  have hV : 0 < V := by unfold V; positivity
  refine ⟨min (L/8) (c*(L/8)),max (V/c) V,by positivity,by positivity,?_⟩
  filter_upwards [hl,eventually_ge_atTop 1] with T hT hT₁
  have ht : 0 < T := one_pos.trans_le hT₁
  have hvar (t : ℝ) := Y.second_variance hf (hc t)
  simp_rw [hvar] at hT ⊢
  have hv : ∫ t in (0:ℝ)..T, X.variance 0 t ≤ V*T^(4/3+ε)*T := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=V*T^(4/3+ε))
      (fun t ht' => ?_)).trans_eq (by rw [sub_zero,abs_of_pos ht])
    rw [uIoc_of_le ht.le] at ht'
    rw [Real.norm_of_nonneg (X.variance_nonneg _ _)]
    rcases le_total t 1 with h|h
    · refine (X.variance_response ht'.1.le one_pos h).trans ?_
      refine le_trans ?_ (le_mul_of_one_le_right hV.le (Real.one_le_rpow hT₁ (by positivity)))
      unfold V
      linarith
    · rw [← hvar]
      exact (hu t h).trans (mul_le_mul (by unfold V; linarith)
        (Real.rpow_le_rpow ht'.1.le ht'.2 (by positivity)) (by positivity) hV.le)
  have mul (x : ℝ) : T^(4/3+x) = T^(1/3+x)*T := by
    rw [← Real.rpow_add_one ht.ne']
    congr 1
    ring
  have mul' : T^(4/3-ε) = T^(1/3-ε)*T := by simpa [sub_eq_add_neg] using mul (-ε)
  have hl' : L/8 * T^(1/3-ε) ≤ X.diffusivity T := by
    have h := hT.trans (X.variance_response ht.le ht le_rfl)
    rw [mul'] at h
    apply le_of_mul_le_mul_right _ ht
    linarith
  have hm := hmean X T ht
  refine ⟨(mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)).trans hl',
    le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)),
    le_trans (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)) ?_,
    le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))⟩
  · rw [div_mul_eq_mul_div,le_div_iff₀ hc₀]
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos ht)
    rw [mul] at hv
    linarith
  · rw [le_inv_mul_iff₀ ht,mul']
    linarith [mul_le_mul_of_nonneg_left hl' (by positivity : 0 ≤ c*T^2)]
  · rw [inv_mul_le_iff₀ ht]
    exact hv.trans_eq (mul_comm ..)


include hf hA hc in
theorem Arcs.time_powers :
    X.I 0 {0} = 0 ∧
    Tendsto (fun T => log (X.diffusivity T)/log T) atTop (𝓝 (1/3)) ∧
    Tendsto (fun T => log (T⁻¹ * ∫ t in (0:ℝ)..T, Y.moment 2 t)/log T) atTop (𝓝 (4/3)) := by
  refine ⟨hA.upper.quiet.atom,log_limit_atTop (x:=id) tendsto_id ?_ ?_,
    log_limit_atTop (x:=id) tendsto_id ?_ ?_⟩
  · intro ε he
    obtain ⟨l,_,hl,_,h⟩ := hA.response_bounds hf hc he
    exact ⟨l,hl,h.mono fun _ h => h.1⟩
  · intro ε he
    obtain ⟨_,u,_,hu,h⟩ := hA.response_bounds hf hc he
    exact ⟨u,hu,h.mono fun _ h => h.2.1⟩
  · intro ε he
    obtain ⟨l,_,hl,_,h⟩ := hA.response_bounds hf hc he
    exact ⟨l,hl,h.mono fun _ h => h.2.2.1⟩
  · intro ε he
    obtain ⟨_,u,_,hu,h⟩ := hA.response_bounds hf hc he
    exact ⟨u,hu,h.mono fun _ h => h.2.2.2⟩

end Kpz.ThermalTransport
