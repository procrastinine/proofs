import Kpz.ThermalCurrent.Weak
import Kpz.ThermalCurrent.Products
import Kpz.LaxChain.Spreading

/-!
# Balancing the transported spin against the remaining current

A product of rows can remove the part of the current orthogonal to
the single-site spin. Its cost is the norm of the spin it transports.
A component of order \(D_k\) along the spin is harmless by the Ward
identity. We keep this term so that the same proof works for the
drift-subtracted current.
-/

noncomputable section

open MeasureTheory Set Filter Topology Real

namespace Kpz.ThermalCurrent

variable {X : ThermalTransport.Spectrum}

/-- The elementary low-frequency price of replacing a product of rows by
the identity, combined with the norm left in the unit frequency interval. -/
lemma Realization.balance {μ : Measure ℝ} (F : Realization μ) (R : Cut F.V F.x)
    {w : ℝ} (hw : 0 < w) (hw₁ : w ≤ 1) :
    √(μ.real (Icc (-w) w)) ≤ ‖F.P (Icc (-1) 1) (R.T F.x)‖ + w * ‖R.b‖ := by
  let U := Icc (-w) w
  have hU : MeasurableSet U := measurableSet_Icc
  have hμ : μ.real U = ‖F.P U F.x‖ ^ 2 := by
    have h := F.spectral.sm_real F.x hU
    rw [F.measure] at h
    exact h
  have hsub : U ⊆ Icc (-1) 1 := Icc_subset_Icc (neg_le_neg hw₁) hw₁
  have hP : F.P U * F.P (Icc (-1) 1) = F.P U := by
    rw [← F.spectral.inter _ _ hU measurableSet_Icc, inter_eq_self_of_subset_left hsub]
  have hnear : ‖F.P U (R.T F.x)‖ ≤ ‖F.P (Icc (-1) 1) (R.T F.x)‖ := by
    have h := F.spectral.norm_le hU (F.P (Icc (-1) 1) (R.T F.x))
    rwa [← mul_apply_eq_comp, hP] at h
  rw [hμ, Real.sqrt_sq (norm_nonneg _)]
  refine le_trans ?_ (add_le_add hnear (R.window F.group F.spectral hw.le))
  change ‖F.P U F.x‖ ≤ _ + ‖F.P U _‖
  rw [map_sub, norm_sub_rev]
  exact norm_le_norm_add_norm_sub' _ _

/-- A consequence of spin conservation that does not require a bound
on the current spectrum. -/
lemma ward_small {B : ℝ} (hb : ∀ k, (X.S k).real univ ≤ B)
    (k : ℝ) {w : ℝ} (hw : 0 < w) :
    Dk k * √(X.currentMass k w) ≤ √B * w := by
  let U := Icc (-w) w
  have hU : MeasurableSet U := measurableSet_Icc
  have hD := Dk_nonneg k
  have hb₀ : 0 ≤ B := (measureReal_nonneg.trans (hb k))
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (X.currentMass_nonneg _ _), Real.sq_sqrt hb₀]
  calc
    _ = ∫ ω in U, ω ^ 2 ∂X.S k := (setIntegral_sq_of_ward (X.ward k) _ hU).symm
    _ ≤ ∫ _ in U, w ^ 2 ∂X.S k := by
      apply setIntegral_mono_on (X.spin_sq_integrable k).integrableOn integrableOn_const hU
      intro z hz
      rw [← sq_abs z]
      exact pow_le_pow_left₀ (abs_nonneg z) (abs_le.mpr hz) _
    _ ≤ _ := by
      rw [setIntegral_const, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((measureReal_mono (subset_univ _)).trans (hb k))
        (sq_nonneg _)

/-- An aggregate estimate on transported spin and on the contraction
of the current. No small-frequency current bound is assumed. -/
def Averaging (I : ℝ → Measure ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ᶠ W : ℝ in atTop, ∀ᵐ k,
    ∃ (F : Realization (I k)) (R : Cut F.V F.x),
      ‖R.b‖ ≤ C * W ^ (1 + η) ∧
      ‖F.P (Icc (-1) 1) (R.T F.x)‖ ≤ C * (W ^ (-(1:ℝ)/2 + η) + Dk k)

private lemma absorb_spin {y d t u C : ℝ} (hy : 0 ≤ y) (hc : 0 < C) (hb : y ≤ C * (t+d) + C * t) (hw : d*y ≤ u) :
    y^2 ≤ 4 * C^2 * t^2 + 2*C*u := by
  have h := mul_le_mul_of_nonneg_left hb hy
  have h' := mul_le_mul_of_nonneg_left hw hc.le
  linarith [sq_nonneg (y - 2*C*t)]

/-- The current estimate of ue:eq:upper in coordinates centred at zero.
The choice \(W=w^{-2/3}\) is independent of the state and of momentum. -/
theorem Averaging.upper (ha : Averaging X.I) (hc : Weak X.I) :
    ThermalTransport.UpperArc X.currentMass := by
  intro δ hδ
  let η := 3 * δ / 4
  let p := 2/3 - δ
  obtain ⟨C,hC,hev⟩ := ha η (by unfold η; positivity)
  obtain ⟨B,hB⟩ := X.spinBound
  let M := 4*C^2 + 2*C*√B
  have hM : 0 < M := by unfold M; positivity
  have hl : ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ᵐ k, X.currentMass k w ≤ M * w ^ p := by
    have hpow : Tendsto (fun w : ℝ => w ^ (-(2:ℝ)/3)) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero (by norm_num)
    filter_upwards [hpow.eventually hev, self_mem_nhdsWithin,
      eventually_le_nhds (show (0:ℝ) < 1 by norm_num) |>.filter_mono nhdsWithin_le_nhds]
      with w h hpos hw₁
    have hw : 0 < w := hpos
    filter_upwards [h] with k hk
    obtain ⟨F,R,hb,hg⟩ := hk
    let t := w ^ (p/2)
    have e₁ : (w ^ (-(2:ℝ)/3)) ^ (-1/2+η) = t := by
      rw [← Real.rpow_mul hw.le]
      unfold t p η
      congr 1
      ring
    have e₂ : w * (C * (w ^ (-(2:ℝ)/3)) ^ (1+η)) = C*t := by
      rw [mul_left_comm, ← Real.rpow_mul hw.le, mul_comm w, ← Real.rpow_add_one hw.ne']
      unfold t p η
      congr 2
      ring
    have hbal := (F.balance R hw hw₁).trans
      (add_le_add hg (mul_le_mul_of_nonneg_left hb hw.le))
    rw [e₁,e₂] at hbal
    have hsq := absorb_spin (sqrt_nonneg _) hC hbal (ward_small hB k hw)
    have ht2 : t^2 = w ^ p := by
      unfold t
      rw [← Real.rpow_two, ← Real.rpow_mul hw.le]
      congr 1
      ring
    rw [Real.sq_sqrt measureReal_nonneg, ht2] at hsq
    have hwp : w ≤ w ^ p := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_ge hw hw₁ (show p ≤ 1 by unfold p; linarith))
    refine hsq.trans ?_
    unfold M
    linarith [mul_le_mul_of_nonneg_left hwp (by positivity : 0 ≤ 2*C*√B)]
  obtain ⟨v,hv,hvi⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hl
  have hv0 : 0 < v := hv
  refine ⟨M * 2 ^ p, v/2, by positivity, by positivity, ?_⟩
  intro k w hw hv'
  have hh := hvi (show 2*w ∈ Ioc (0:ℝ) v from ⟨by positivity, by linarith⟩)
  refine (extend_upper hc (by linarith : w < 2*w) hh k).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) hw.le, mul_assoc]

end Kpz.ThermalCurrent
