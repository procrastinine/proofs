import Kpz.ThermalCorrected.ProbeShift
import Kpz.ThermalCurrent.Pairing

/-!
# Frequency tails of a time integral

An upper power for the norm of the projected vector bounds the part
of its time integral outside any interval about zero, uniformly in
the duration. The argument uses the same change of frequency scale
as the static pairing estimate.
-/

noncomputable section
open MeasureTheory Filter Set Kpz.ThermalCurrent
open scoped Topology InnerProductSpace ENNReal

namespace Kpz.ThermalTransport

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : ℝ → H →L[ℂ] H} {P : Set ℝ → H →L[ℂ] H}

namespace timeSum

variable (hv : Inputs.UGroup V) (hp : Inputs.SpecRes V P) (x : H)

/-- Translating by the duration is a unitary whose difference from
the identity is the derivative of the time integral. -/
def shifted (hv : Inputs.UGroup V) (x : H) (T : ℝ) : Cut V x where
  T := V T
  b := timeSum V T x
  contraction := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y =>
    by rw [hv.norm_map,one_mul]
  commute := fun t => by rw [← hv.add,← hv.add,add_comm]
  flux := derivative hv T x

private lemma price_eq (M : ℝ) {a : ℝ} (ha : a < 1) :
    2*M*2^a + shellCost M a * 2^(a-1) = shellCost M a := by
  have h : (0:ℝ) < 1 - 2^(a-1) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hm : shellCost M a * (1 - 2^(a-1)) = 2*M*2^a := div_mul_cancel₀ _ h.ne'
  linarith

include hv hp

theorem tail {M a : ℝ} (hM : 0 < M) (ha : a < 1)
    (hu : ∀ w : ℝ, 0 < w → ‖P (Icc (-w) w) x‖ ≤ M*w^a)
    (T : ℝ) {w : ℝ} (hw : 0 < w) :
    ‖P (Icc (-w) w)ᶜ (timeSum V T x)‖ ≤ shellCost M a * w^(a-1) := by
  let R := shifted hv x T
  have round (n : ℕ) : ∀ t : ℝ, 0 < t →
      ‖P (Icc (-t) t)ᶜ R.b‖ ≤ shellCost M a*t^(a-1) + 2*‖x‖ / (2^n*t) := by
    induction n with
    | zero =>
      intro t ht
      have he := R.away hv hp ht.le (measurableSet_Icc (a := -t) (b := t)).compl
        fun ω hω => le_of_not_gt fun hc => hω (abs_le.mp hc.le)
      have hh := hp.norm_le (measurableSet_Icc (a := -t) (b := t)).compl x
      rw [pow_zero,one_mul]
      have hc := shellCost_pos hM ha
      exact le_trans ((le_div_iff₀' ht).mpr (he.trans (by gcongr)))
        (le_add_of_nonneg_left (by positivity))
    | succ n ih =>
      intro t ht
      let A := Icc (-t) t
      let B := Icc (-(2*t)) (2*t)
      have hA : MeasurableSet A := measurableSet_Icc
      have hB : MeasurableSet B := measurableSet_Icc
      have hsub : A ⊆ B := Icc_subset_Icc (by linarith) (by linarith)
      have he : Aᶜ = B \ A ∪ Bᶜ := by ext ω; simp; grind
      have hd : Disjoint (B \ A) Bᶜ := disjoint_compl_right.mono_left sdiff_subset
      have hh : ‖P (B \ A) x‖ ≤ ‖P B x‖ := by
        have hm : P (B \ A) * P B = P (B \ A) := by
          rw [← hp.inter _ _ (hB.diff hA) hB,inter_eq_self_of_subset_left sdiff_subset]
        have hv' := hp.norm_le (hB.diff hA) (P B x)
        rwa [← mul_apply_eq_comp,hm] at hv'
      have h := R.away hv hp ht.le (hB.diff hA)
        fun ω hω => le_of_not_gt fun hc => hω.2 (abs_le.mp hc.le)
      have hs : ‖P (B \ A) R.b‖ ≤ 2*M*2^a*t^(a-1) := by
        apply le_trans ((le_div_iff₀' ht).mpr h)
        apply le_trans (b := 2*(M*(2*t)^a)/t)
        · gcongr
          exact hh.trans (hu _ (by positivity))
        rw [Real.mul_rpow (by norm_num) ht.le,Real.rpow_sub_one ht.ne']
        exact le_of_eq (by ring)
      change ‖P Aᶜ R.b‖ ≤ _
      rw [he,hp.union (hB.diff hA) hB.compl hd,add_apply]
      refine (norm_add_le _ _).trans ((add_le_add hs (ih (2*t) (by positivity))).trans ?_)
      rw [Real.mul_rpow (by norm_num) ht.le,pow_succ (2:ℝ) n,mul_assoc ((2:ℝ)^n) 2 t]
      linarith [congrArg (fun d : ℝ => d*t^(a-1)) (price_eq M ha)]
  have hlim : Tendsto (fun n : ℕ => 2*‖x‖ / (2^n*w)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (2:ℝ)>1)).atTop_mul_const hw)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x:=shellCost M a*w^(a-1))).add hlim)
    (Eventually.of_forall fun n => round n w hw)

theorem split {M a : ℝ} (hM : 0 < M) (ha : a < 1)
    (hu : ∀ w : ℝ, 0 < w → ‖P (Icc (-w) w) x‖ ≤ M*w^a)
    {T w : ℝ} (hT : 0 ≤ T) (hw : 0 < w) :
    ‖timeSum V T x‖ ≤ T*‖P (Icc (-w) w) x‖ + shellCost M a*w^(a-1) := by
  let A := Icc (-w) w
  have hA : MeasurableSet A := measurableSet_Icc
  have h : timeSum V T x = P A (timeSum V T x) + P Aᶜ (timeSum V T x) := by
    rw [← add_apply,← hp.union hA hA.compl disjoint_compl_right,union_compl_self,
      hp.univ,one_apply_eq_self]
  have he : P A (timeSum V T x) = timeSum V T (P A x) := by
    apply commute hv
    intro t y
    have hh := hp.comm hv (M:= V t) (fun u => by rw [← hv.add,← hv.add,add_comm]) hA
    exact (DFunLike.congr_fun hh y).symm
  rw [h,he]
  exact (norm_add_le _ _).trans (add_le_add (norm_le hv hT _) (tail hv hp x hM ha hu T hw))

theorem growth {M a : ℝ} (hM : 0 < M) (ha : a < 1)
    (hu : ∀ w : ℝ, 0 < w → ‖P (Icc (-w) w) x‖ ≤ M*w^a)
    {T : ℝ} (hT : 0 < T) :
    ‖timeSum V T x‖ ≤ (M+shellCost M a)*T^(1-a) := by
  refine (split hv hp x hM ha hu hT.le (inv_pos.mpr hT)).trans
    ((add_le_add (mul_le_mul_of_nonneg_left (hu _ (by positivity)) hT.le) le_rfl).trans_eq ?_)
  rw [Real.inv_rpow hT.le,Real.inv_rpow hT.le,← Real.rpow_neg hT.le,
    ← Real.rpow_neg hT.le,neg_sub,add_mul]
  conv_rhs => lhs; rw [sub_eq_add_neg,Real.rpow_add hT,Real.rpow_one]
  ring

end timeSum

end Kpz.ThermalTransport
