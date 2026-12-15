module

public import Kpz.Profile.WaveProjectionSumProcess
public import Kpz.Profile.WaveProjectionSumMoment

/-!
# Logarithmic moment bound for a sum of random projections

At each stage the observed projection commutes with the predicted
sum of the remaining projections. A uniform bound on this prediction
then controls the norm of the entire sum with only logarithmic
dependence on the matrix dimension.
-/

@[expose] public section

noncomputable section

open Matrix NormedSpace
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.ProjectionSum

variable {n : ℕ}

open MeasureTheory Set Filter

variable {m : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
  {P : Fin m → Ω → Operator n} {K : ℝ}

def PredictableBound (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (P : Fin m → Ω → Operator n) (K : ℝ) : Prop :=
  ∀ j : Fin m, ∀ᵐ w ∂μ, predict μ ℱ P (j.val+1) w ≤ K • (1 : Operator n) ∧
    Commute (P j w) (predict μ ℱ P (j.val+1) w)

namespace Observed

variable (h : Observed μ ℱ P) (hk : 0 ≤ K) (hf : PredictableBound μ ℱ P K)

omit [IsProbabilityMeasure μ] in
include h hf in
private lemma incoming (j : Fin m) :
    ∀ᵐ w ∂μ, input μ ℱ P (j.val+1) w + P j w ∈ Icc 1 ((K+2) • (1 : Operator n)) := by
  filter_upwards [h.input_lower (j.val+1),hf j,h.projection j] with w hw hy hp
  refine ⟨hw.trans (le_add_of_nonneg_right hp.nonneg),?_⟩
  refine (add_le_add (add_le_add_right hy.1 1) hp.le_one).trans_eq ?_
  rw [show K+2=1+K+1 by ring,add_smul,add_smul,one_smul]

include h hk hf in
private lemma interval (i : ℕ) (hi : i ≤ m) :
    ∀ᵐ w ∂μ, input μ ℱ P i w ∈ Icc 1 ((K+2) • (1 : Operator n)) := by
  rcases hi.eq_or_lt with rfl|hi
  · filter_upwards with w
    simp only [input,predict_end,Pi.zero_apply,add_zero]
    refine ⟨le_rfl,?_⟩
    simpa using smul_le_smul_of_nonneg_right (show (1:ℝ) ≤ K+2 by linarith)
      (zero_le_one : (0:Operator n) ≤ 1)
  let j : Fin m := ⟨i,hi⟩
  have hc := condExp_mono (m:=ℱ i) ((integrable_augmented μ ℱ P (i+1)).add (h.integrable j))
    (integrable_const ((K+2) • (1 : Operator n))) ((h.incoming hf j).mono fun _ hw => hw.2)
  rw [condExp_const (ℱ.le i)] at hc
  filter_upwards [h.input_lower i,h.tower j,hc] with w hw he hb
  exact ⟨hw,he.symm.trans_le hb⟩

private def pot (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (P : Fin m → Ω → Operator n)
    (K : ℝ) (i : ℕ) (w : Ω) :=
  potential ((1/(K+2)) • past P i w) (input μ ℱ P i w)

omit [IsProbabilityMeasure μ] in
include h hk in
private lemma scaled (i : ℕ) : ∀ᵐ w ∂μ, (1/(K+2)) • past P i w ∈
    Icc 0 ((1/(K+2)) • ((m:ℝ) • (1 : Operator n))) := by
  filter_upwards [h.past_bounds i] with w hw
  exact ⟨smul_nonneg (by positivity) hw.1,smul_le_smul_of_nonneg_left hw.2 (by positivity)⟩

include h hk hf in
private lemma finite (i : ℕ) (hi : i ≤ m) : Integrable (pot μ ℱ P K i) μ :=
  integrable_potential
    ((((h.past_measurable i).mono (ℱ.le i)).const_smul (1/(K+2))).aestronglyMeasurable)
    (measurable_input μ ℱ P i) (h.scaled hk i) (h.interval hk hf i hi)

include h hk hf in
private lemma decrease (j : Fin m) :
    ∫ w, pot μ ℱ P K (j.val+1) w ∂μ ≤ ∫ w, pot μ ℱ P K j.val w ∂μ := by
  let i := j.val
  have hA : StronglyMeasurable[ℱ i] (fun w => (1/(K+2)) • past P i w) :=
    (h.past_measurable i).const_smul (1/(K+2))
  have hB := ((integrable_augmented μ ℱ P (i+1)).add (h.integrable j)).aestronglyMeasurable
  have hJ := adapted_jensen (ℱ.le i) hA hB (measurable_input μ ℱ P i)
    (smul_nonneg (by positivity : 0 ≤ 1/(K+2)) (smul_nonneg (Nat.cast_nonneg m) zero_le_one))
    (h.scaled hk i) (h.incoming hf j) (h.interval hk hf i j.isLt.le) (h.tower j)
  refine le_trans (integral_mono_ae (h.finite hk hf (j.val+1) j.isLt)
    (integrable_potential (hA.mono (ℱ.le i)).aestronglyMeasurable hB
      (h.scaled hk i) (h.incoming hf j)) ?_) hJ
  filter_upwards [h.scaled hk i,h.input_lower (i+1),hf j,h.projection j] with w ha hb hc hp
  simp only [pot,past_step,Pi.add_apply,smul_add]
  refine potential_step hk ha.1.posSemidef.isHermitian hp hb ?_
    ((Commute.one_right _).add_right hc.2)
  rw [add_smul,one_smul,add_comm (K • (1 : Operator n))]
  exact add_le_add_right hc.1 1

include h hk hf in
theorem trace_bound :
    (∫ w, traceExp ((1/(K+2)) • ∑ j, P j w) ∂μ) ≤ (n:ℝ)*(K+2) := by
  have hi (i : ℕ) (hi : i ≤ m) :
      ∫ w, pot μ ℱ P K i w ∂μ ≤ (n:ℝ)*(K+2) := by
    induction i with
    | zero =>
      have hh : ∀ᵐ w ∂μ, pot μ ℱ P K 0 w ≤ (n:ℝ)*(K+2) := by
        filter_upwards [h.interval hk hf 0 (Nat.zero_le _)] with w hw
        simp only [pot,past_zero,Pi.zero_apply,smul_zero,potential,zero_add,traceExp,
          CFC.exp_log _ (positive_of_one_le hw.1).isStrictlyPositive]
        exact (tr_mono hw.2).trans_eq (by rw [tr_smul,tr_one,mul_comm])
      simpa using integral_mono_ae (h.finite hk hf 0 (Nat.zero_le _))
        (integrable_const ((n:ℝ)*(K+2))) hh
    | succ i ih => exact (h.decrease hk hf ⟨i,hi⟩).trans (ih (Nat.le_of_succ_le hi))
  simpa only [pot,past_end,Finset.sum_apply,input,predict_end,Pi.zero_apply,
    add_zero,potential,CFC.log_one] using hi m le_rfl

include h hk hf in
theorem moment [NeZero n] {q : ℕ} (hq : 0 < q) :
    Control μ q (fun w => ‖∑ j, P j w‖)
      ((K+2)*(Real.log ((n:ℝ)*(K+2)) + q)) := by
  have hm := ((h.past_measurable m).mono (ℱ.le _)).aestronglyMeasurable (μ:=μ)
  have hi : Integrable (fun w => pot μ ℱ P K m w) μ := h.finite hk hf m le_rfl
  simp only [pot,past_end,Finset.sum_apply,input,predict_end,Pi.zero_apply,
    add_zero,potential,CFC.log_one] at hi
  have hn : (1:ℝ) ≤ n := by exact_mod_cast NeZero.one_le (n:=n)
  apply control_of_exp hq (one_le_mul_of_one_le_of_one_le hn (by linarith)) (by positivity)
    _ _ hi (h.trace_bound hk hf)
  · simpa only [past_end,Finset.sum_apply] using hm.norm
  filter_upwards [h.past_bounds m] with w hw
  rw [past_end,Finset.sum_apply] at hw
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact exp_norm_le_trace hw.1 (by positivity)

end Observed

end Kpz.Profile.UniformColour.Certificate.Square.ProjectionSum
