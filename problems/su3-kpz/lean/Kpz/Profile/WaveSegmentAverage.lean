import Kpz.Profile.WaveSegmentInput

/-!
# Summing the four first variations and their quadratic error
-/

noncomputable section

open MeasureTheory Filter Real Set
open scoped Topology Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical

open Square Square.Disk Square.Disk.Table Square.Resampling

namespace Replacement

private lemma five (a b c d e r : ℝ) :
    (r*(a+b+c+d)+r^2*e)^2 ≤ 5*r^2*(a^2+b^2+c^2+d^2) + 5*r^4*e^2 := by
  linarith only [sq_nonneg (r*a-r*b),sq_nonneg (r*a-r*c),sq_nonneg (r*a-r*d),
    sq_nonneg (r*b-r*c),sq_nonneg (r*b-r*d),sq_nonneg (r*c-r*d),
    sq_nonneg (r*a-r^2*e),sq_nonneg (r*b-r^2*e),sq_nonneg (r*c-r^2*e),
    sq_nonneg (r*d-r^2*e)]

theorem averaged_cost {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℂ} {F : Bool → Bool → Ω → ℂ} {M : Ω → ℝ} {S r c : ℝ}
    (_hr : 0 ≤ r) (hm : Integrable (fun p => M p ^ 2) μ)
    (hc : (∫ p, M p ^ 2 ∂μ) ≤ c)
    (hi : ∀ i j, Integrable (fun p => ‖F i j p‖^2) μ)
    (he : ∀ i j, (∫ p, ‖F i j p‖^2 ∂μ) ≤ (6*S)^2)
    (hp : ∀ᵐ p ∂μ, ‖f p‖ ≤ r*(‖F false false p‖+‖F false true p‖+
      ‖F true false p‖+‖F true true p‖) + r^2*M p) :
    (∫ p, ‖f p‖^2 ∂μ) ≤ r^2*(40*S)^2 + r^4*(5*c) := by
  have hu := (hi false false).add (hi false true)
  have hv := hu.add (hi true false)
  have hw := hv.add (hi true true)
  have hj := hw.const_mul (5*r^2)
  have hk := hm.const_mul (5*r^4)
  refine (integral_mono_of_nonneg (Eventually.of_forall (fun p => sq_nonneg ‖f p‖))
    (hj.add hk) ?_).trans ?_
  · filter_upwards [hp] with p hf
    exact (pow_le_pow_left₀ (norm_nonneg (f p)) hf 2).trans
      (five ‖F false false p‖ ‖F false true p‖ ‖F true false p‖ ‖F true true p‖ (M p) r)
  · rw [integral_add' hj hk, integral_const_mul, integral_const_mul, integral_add' hv (hi true true),
      integral_add' hu (hi true false),integral_add' (hi false false) (hi false true)]
    have ht := add_le_add (add_le_add (add_le_add (he false false) (he false true))
      (he true false)) (he true true)
    refine (add_le_add (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 5*r^2))
      (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 5*r^4))).trans ?_
    linarith only [sq_nonneg (r*S)]

end Replacement

open Replacement

variable {l L : ℝ}

private lemma allowance (hL : 1 < L) {n : ℝ} (hn : L^9 ≤ n) :
    2*L*(40*log L*Variation.scale L n)^2 ≤ scalarVariance L n := by
  have hl := zero_lt_one.trans hL
  have hg := Real.log_pos hL
  have hp := (pow_pos hl _).trans_le hn
  unfold Variation.scale scalarVariance
  rw [mul_pow,div_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),
    ← pow_mul (cap L),Nat.mul_comm 3 2,pow_mul (cap L),cap_sq hl]
  field_simp
  norm_num

theorem scalar_variance_of_local (n : ℕ) [NeZero n]
    (hL : 10^27 ≤ L) (hn : L^9 ≤ n) (hl₀ : 0 ≤ l) (hl₁ : l ≤ L) (a b : ℂ)
    (hp : ∀ e : Bool, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ u y : ℝ,
      0 ≤ u → 0 ≤ y → u+r^2+y=l →
      price e (record (n:=n) e a b) (r^2) u y l ≤
        r^2*(40*Real.log L*Variation.scale L n)^2 + r^4*C) :
    (∫ A, ‖Table.observation 1 (spectral 1 a,spectral 1 b) A -
      angularMean (distributionAt n l) (Table.loop 1) (a,b)‖^2 ∂distributionAt n l)
      ≤ scalarVariance L n := by
  let c := (40*Real.log L*Variation.scale L n)^2
  have hh : 2*l*c ≤ scalarVariance L n :=
    (mul_le_mul_of_nonneg_right (by linarith : 2*l ≤ 2*L) (sq_nonneg _)).trans
      (allowance (by linarith) hn)
  apply le_trans _ hh
  have ht : Tendsto (fun ε : ℝ => 2*l*(c+ε)) (𝓝[>] 0) (𝓝 (2*l*c)) := by
    have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hid.const_add c).const_mul (2*l)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  apply scalar_bound hl₀
  intro e
  obtain ⟨C,_,hh'⟩ := hp e
  have hlim : Tendsto (fun r : ℝ => r^2*C) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hid.pow 2).mul_const C
  filter_upwards [hh',hlim.eventually (gt_mem_nhds (show 0 < ε from hε))] with r hr hc
  intro u y hu hy he
  exact (hr u y hu hy he).trans (by
    change r^2*c+r^4*C ≤ r^2*(c+ε)
    linarith only [mul_le_mul_of_nonneg_left (show r^2*C ≤ ε from le_of_lt hc) (sq_nonneg r)])

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical
