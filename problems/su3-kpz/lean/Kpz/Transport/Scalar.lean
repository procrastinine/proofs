import Kpz.Transport.ScalarFamily
import Kpz.Transport.ScalarRegimes
import Kpz.Transport.ScalarInterior
import Kpz.Transport.ScalarRowsMomentum
import Kpz.Transport.ScalarDensity
import Kpz.Transport.ScalarGrowth
import Kpz.Transport.ScalarResolvent

/-! # A scalar countermodel to a uniform three-halves-scale charge window -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace Kpz.Transport.Scalar

private lemma checked_rows {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) (u k h : ℝ) (hh : 0 < h)
    (hreg : k ≠ 0 → Regular k) :
    oneRow (currentAt k) d s u k h ∧ twoRow (currentAt k) d s u k h := by
  by_cases hk : k = 0
  · subst k; rw [currentAt_zero]
    have : IsFiniteMeasure zeroCurrent := ⟨by rw [zeroCurrent_univ]; norm_num⟩
    obtain ⟨hR,hC⟩ := zero_regime h hh
    have hD : Dk 0 = 0 := by simp [Dk]
    refine ⟨row_of_mass_or_product hd hs u 0 h hR,two_of_tilt hd hs u 0 hh (by rw [hD]) (by rw [hD]; norm_num)
      (tilt_of_clipped hd hs u hh ?_) (Or.inr (by rw [hD]; simpa using hh.le))⟩
    simpa [Real.rpow_neg hh.le,div_eq_mul_inv] using hC
  let x := xAt k
  let y := yAt k
  have r := hreg hk
  have hp : Parameters x y := r.params
  have hx := hp.x_pos
  have hD : Dk k = x^6 := (xAt_six r.d_pos).symm
  have hI : currentAt k = I x y := if_neg hk
  rw [hI]
  have : IsFiniteMeasure (I x y) := ⟨by rw [I_univ hp]; norm_num⟩
  by_cases hf : h ≤ 16*x^9*(y^3)^3
  · obtain ⟨hR,hC⟩ := atom_regime hp hh hf
    have hsqrt : Real.sqrt (Dk k) = x^3 := by
      rw [hD,show x^6 = (x^3)^2 by ring,Real.sqrt_sq (by positivity)]
    rw [← hsqrt] at hR hC
    exact ⟨row_of_large_tail hd hs u k h r.d_pos r.d_small hR,two_of_large_clipped hd hs u k hh r.d_pos r.d_small hC⟩
  have hcut : 2*(Dk k)^3 ≤ h := by
    rw [hD]
    have h18 : x^18 ≤ x^9 := pow_le_pow_of_le_one hx.le hp.x_le (by decide)
    have hy9 : 1 ≤ (y^3)^3 := one_le_pow₀ (one_le_pow₀ hp.y_ge)
    nlinarith [mul_le_mul_of_nonneg_left hy9 (show 0 ≤ x^9 by positivity)]
  suffices HC : (3/5 ≤ psi (I x y) h ∨ 11/5 ≤ rbar (I x y) h * Real.sqrt (psi (I x y) h)) ∧
      min (3*h^(-(1/3:ℝ))) ((3/2)/h) ≤ clippedCurrent (I x y) h by
    exact ⟨row_of_mass_or_product hd hs u k h HC.1,two_of_tilt hd hs u k hh r.d_pos.le r.d_small
      (tilt_of_clipped hd hs u hh (by simpa [Real.rpow_neg hh.le,div_eq_mul_inv] using HC.2)) (Or.inr hcut)⟩
  by_cases he : h ≤ x^6
  · obtain ⟨hR,hC⟩ := middle_regime hp r.x_small r.amp_lower (le_of_not_ge hf) he
    exact ⟨Or.inr hR,(min_le_left _ _).trans hC⟩
  · exact exterior_regime hp hh (lt_of_not_ge he)

def TwoParameter (μ : Measure ℝ) (d s : ℕ) (u k b : ℝ) : Prop :=
  |b| * (2*|u| *gam d s/(Wu s u)^2)*|Real.cos k-(1-1/Wu s u)| - gam d s*(1+(1-1/Wu s u))/(2*Wu s u)
    ≤ (rowFactor k (Wu s u))^2 * ∫ w : ℝ, b^2/(1+Real.sqrt (1+b^2*w^2)) ∂μ

structure Countermodel (d : ℕ) (r : ℝ) : Prop where
  radius : 0 < r
  data : ∀ k ∈ Icc (-r) r, ScalarData k
  weak : ∀ f : ℝ →ᵇ ℝ,
    ContinuousOn (fun k => ∫ w, f w ∂currentAt k) (Icc (-r) r) ∧
    ContinuousOn (fun k => ∫ w, f w ∂chargeAt k) (Icc (-r) r)
  rows : ∀ k ∈ Icc (-r) r, ∀ (s : ℕ), 1 ≤ s → ∀ (u : ℝ),
    (∀ h > 0, oneRow (currentAt k) d s u k h) ∧ (∀ b : ℝ, TwoParameter (currentAt k) d s u k b)
  zero_charge : chargeAt 0 = Measure.dirac 0
  zero_current : currentAt 0 = (volume.restrict (Icc (-1:ℝ) 1)).withDensity
    (fun w => ENNReal.ofReal ((2/3:ℝ)*|w|^(-(1/3:ℝ))))
  resolvent : ∀ k ∈ Icc (-r) r, ∀ v : ℝ, 0 < v →
    response zeroCurrent (Real.sqrt ((v^2+32*(Dk k)^2)/2)) / (1+32*(Dk k)^2/v^2) ≤ response (currentAt k) v
  growth : ∀ t : ℝ, 1 ≤ t → t*Real.log t ≤ (11/6:ℝ)*t^(4/3:ℝ) ∧
    (11/6:ℝ)*t^(4/3:ℝ) ≤ secondMoment t ∧ secondMoment t ≤ 6*t^(4/3:ℝ)
  empty_window : ∀ θ A : ℝ, 0 < θ → θ < A →
    ∀ᶠ k in 𝓝[≠] 0, chargeAt k (window ((Dk k)^(3/2:ℝ)) θ A) = 0

/-- The scalar family satisfies the Ward identity, all real-rapidity floors, a logarithmic
current bound, both rapidity-row tests and the quantitative zero-wavevector comparisons.
Every fixed frequency window on the three-halves scale is eventually empty. -/
theorem scalar_model (d : ℕ) (hd : 2 ≤ d) : ∃ r : ℝ, Countermodel d r := by
  obtain ⟨r,hr,h⟩ := regular_neighborhood
  refine ⟨r,hr,?_,I_S_continuous h,?_,chargeAt_zero,currentAt_zero.trans zero_current_density,
    fun k hk _ hv => response_comparison_at hv (fun hn => (h k hk hn).params) (fun hn => (h k hk hn).d_pos),fun _ ht => second_moment_growth ht,fun θ A hθ _ => no_fixed_window hθ⟩
  · intro k hk
    rcases eq_or_ne k 0 with rfl | h0
    · exact data_zero
    · exact data_of_regular h0 (h k hk h0)
  · intro k hk s hs u
    have H := fun (h' : ℝ) (hh : 0 < h') => checked_rows hd hs u k h' hh (h k hk)
    exact ⟨fun h' hh => (H h' hh).1,fun b => two_parameter_of_scaled hs u k b (fun h' hh => (H h' hh).2)⟩

/-- There is no positive lower fraction on a fixed three-halves-scale window in this family. -/
theorem no_positive_fraction (θ A b : ℝ) (hθ : 0 < θ) (hb : 0 < b) :
    ¬ ∀ᶠ k in 𝓝[≠] 0, ENNReal.ofReal b ≤ chargeAt k (window ((Dk k)^(3/2:ℝ)) θ A) := by
  intro H
  obtain ⟨k,hk,h0⟩ := (H.and (no_fixed_window (A := A) hθ)).exists
  rw [h0] at hk
  exact (ENNReal.ofReal_pos.mpr hb).not_ge hk

end Kpz.Transport.Scalar
