import Kpz.ThermalCurrent.Cut

/-!
# A lower bound from the static pairing at a cut

Splitting the pairing into frequency intervals costs only one inverse
power of frequency. The change in the current is a derivative of the cut in the
sense of the flux equation, so both factors in the resulting bound can
be estimated with the current measure itself.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal

namespace Kpz.ThermalCurrent

/-- The cost of the portion of a pairing above unit frequency for an
upper bound with exponent \(a<1\). -/
def shellCost (M a : ℝ) := (2 * M * 2 ^ a) / (1 - 2 ^ (a - 1))

lemma shellCost_pos {M a : ℝ} (hM : 0 < M) (ha : a < 1) : 0 < shellCost M a := by
  have : (0:ℝ) < 1 - 2 ^ (a - 1) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  unfold shellCost
  positivity

private lemma shellCost_eq (M : ℝ) {a : ℝ} (ha : a < 1) :
    2 * M * 2 ^ a + shellCost M a * 2 ^ (a - 1) = shellCost M a := by
  have h : (0:ℝ) < 1 - 2 ^ (a - 1) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hmul : shellCost M a * (1 - 2 ^ (a - 1)) = 2 * M * 2 ^ a :=
    div_mul_cancel₀ _ h.ne'
  linarith

namespace Cut

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {V : ℝ → H →L[ℂ] H} {P : Set ℝ → H →L[ℂ] H} {x : H}
  (R : Cut V x) (hv : Inputs.UGroup V) (hp : Inputs.SpecRes V P)

include hv hp in
lemma away_pairing {w : ℝ} (hw : 0 < w) {B : Set ℝ} (hB : MeasurableSet B)
    (haway : ∀ ω ∈ B, w ≤ |ω|) :
    ‖⟪x, P B R.b⟫_ℂ‖ ≤ 2 * (hp.sm x).real B / w := by
  rw [← hp.inner_proj hB, hp.sm_real _ hB, le_div_iff₀ hw]
  calc
    _ ≤ ‖P B x‖ * ‖P B R.b‖ * w := by gcongr; exact norm_inner_le_norm _ _
    _ = ‖P B x‖ * (w * ‖P B R.b‖) := by ring
    _ ≤ ‖P B x‖ * (2 * ‖P B x‖) :=
      mul_le_mul_of_nonneg_left (R.away hv hp hw.le hB haway) (norm_nonneg _)
    _ = _ := by ring

include hv hp in
private lemma dyadic_step {M a : ℝ}
    (hu : ∀ u : ℝ, 0 < u → (hp.sm x).real (Icc (-u) u) ≤ M * u ^ a)
    {w : ℝ} (hw : 0 < w) :
    ‖⟪x, P (Icc (-w) w)ᶜ R.b⟫_ℂ‖ ≤
      (2 * M * 2 ^ a) * w ^ (a - 1) + ‖⟪x, P (Icc (-(2*w)) (2*w))ᶜ R.b⟫_ℂ‖ := by
  let A := Icc (-w) w
  let B := Icc (-(2*w)) (2*w)
  have hA : MeasurableSet A := measurableSet_Icc
  have hB : MeasurableSet B := measurableSet_Icc
  have hab : A ⊆ B := Icc_subset_Icc (by linarith) (by linarith)
  have hsplit : Aᶜ = (B \ A) ∪ Bᶜ := by grind
  have hd : Disjoint (B \ A) Bᶜ := disjoint_left.mpr fun _ h h' => h' h.1
  have hs : ‖⟪x, P (B \ A) R.b⟫_ℂ‖ ≤ (2 * M * 2 ^ a) * w ^ (a - 1) := by
    have bound := R.away_pairing hv hp hw (hB.diff hA)
      (fun ω hω => le_of_not_gt fun h => hω.2 (abs_le.mp h.le))
    have hm : (hp.sm x).real (B \ A) ≤ M * (2*w) ^ a :=
      (measureReal_mono sdiff_subset).trans (hu (2*w) (by positivity))
    refine bound.trans ?_
    calc
      _ ≤ 2 * (M * (2*w) ^ a) / w := by gcongr
      _ = _ := by rw [Real.mul_rpow (by norm_num) hw.le, Real.rpow_sub_one hw.ne']; ring
  change ‖⟪x, P Aᶜ R.b⟫_ℂ‖ ≤ _
  rw [hsplit, hp.union (hB.diff hA) hB.compl hd, add_apply, inner_add_right]
  exact (norm_add_le _ _).trans (add_le_add_left hs _)

include hv hp in
theorem tail_pairing {M a : ℝ} (hM : 0 < M) (ha : a < 1)
    (hu : ∀ u : ℝ, 0 < u → (hp.sm x).real (Icc (-u) u) ≤ M * u ^ a)
    {w : ℝ} (hw : 0 < w) :
    ‖⟪x, P (Icc (-w) w)ᶜ R.b⟫_ℂ‖ ≤ shellCost M a * w ^ (a - 1) := by
  have round (n : ℕ) : ∀ t : ℝ, 0 < t →
      ‖⟪x, P (Icc (-t) t)ᶜ R.b⟫_ℂ‖ ≤
        shellCost M a * t ^ (a - 1) + 2 * ‖x‖ ^ 2 / (2 ^ n * t) := by
    induction n with
    | zero =>
      intro t ht
      have h := R.away_pairing hv hp ht (measurableSet_Icc (a := -t) (b := t)).compl
        fun ω hω => le_of_not_gt fun hc => hω (abs_le.mp hc.le)
      have hle := measureReal_mono (μ := hp.sm x) (subset_univ (Icc (-t) t)ᶜ)
      rw [hp.sm_real_univ] at hle
      have hpos := shellCost_pos hM ha
      rw [pow_zero, one_mul]
      exact h.trans ((by gcongr : _ ≤ 2 * ‖x‖ ^ 2 / t).trans (le_add_of_nonneg_left (by positivity)))
    | succ n ih =>
      intro t ht
      refine (R.dyadic_step hv hp hu ht).trans ((add_le_add_right (ih (2*t) (by positivity)) _).trans ?_)
      rw [Real.mul_rpow (by norm_num) ht.le, pow_succ (2 : ℝ) n, mul_assoc ((2:ℝ)^n) 2 t]
      have h := congrArg (fun d : ℝ => d * t ^ (a-1)) (shellCost_eq M ha)
      linarith
  have hlim : Tendsto (fun n : ℕ => 2 * ‖x‖ ^ 2 / ((2:ℝ)^n * w)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const hw)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x := shellCost M a * w ^ (a - 1))).add hlim)
    (Eventually.of_forall fun n => round n w hw)

include hv hp in
theorem pairing {M a : ℝ} (hM : 0 < M) (ha : a < 1)
    (hu : ∀ u : ℝ, 0 < u → (hp.sm x).real (Icc (-u) u) ≤ M * u ^ a)
    {w : ℝ} (hw : 0 < w) :
    ‖⟪x,R.b⟫_ℂ‖ ≤ Real.sqrt ((hp.sm x).real (Icc (-w) w)) * ‖R.b‖ +
      shellCost M a * w ^ (a - 1) := by
  let B := Icc (-w) w
  have hB : MeasurableSet B := measurableSet_Icc
  have near : ‖⟪x, P B R.b⟫_ℂ‖ ≤ Real.sqrt ((hp.sm x).real B) * ‖R.b‖ := by
    rw [← hp.inner_proj_left hB, hp.sm_real _ hB, Real.sqrt_sq (norm_nonneg _)]
    exact norm_inner_le_norm _ _
  have s : R.b = P B R.b + P Bᶜ R.b := by
    rw [← add_apply, ← hp.union hB hB.compl disjoint_compl_right,
      union_compl_self, hp.univ, one_apply_eq_self]
  conv_lhs => rw [s, inner_add_right]
  exact (norm_add_le _ _).trans (add_le_add near (R.tail_pairing hv hp hM ha hu hw))

end Cut
end Kpz.ThermalCurrent
