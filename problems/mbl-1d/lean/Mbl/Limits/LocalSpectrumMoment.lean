module

public import Mbl.Limits.CutMoment
public import Mbl.Limits.LocalSpectrumRadius

/-!
# A negative moment of the local-spectrum prefactor

Suppose the lower tail of the thermal overlap is bounded by a power,
and the upper tail of the search distance by an exponential. Taking
the maximum of the two scaled logarithmic costs avoids any independence
assumption on the disorder.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open MeasureTheory Filter
open scoped Topology ENNReal

namespace Slow

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f M : Ω → ℝ} {κ p ν b A K : ℝ}

private lemma joint_tail (hν : 0 < ν) (hb : 0 < b)
    (hf : ∀ u : ℝ, 0 < u → u ≤ 1 → P.real {ω | f ω ≤ u} ≤ A * u^ν)
    (hM : ∀ u : ℝ, 1 ≤ u → P.real {ω | u < M ω} ≤ K * Real.exp (-b*u))
    (u : ℝ) (hu : 1 ≤ u) :
    P.real {ω | u < max (-ν * Real.log (f ω)) (min b 1 * M ω)} ≤
      (A + K) * Real.exp (-u) := by
  let d := min b 1
  have hd : 0 < d := lt_min hb zero_lt_one
  have hu₀ := zero_lt_one.trans_le hu
  let v := Real.exp (-u / ν)
  have hv : 0 < v := Real.exp_pos _
  have hv₁ : v ≤ 1 := Real.exp_le_one_iff.mpr (by
    rw [neg_div]
    exact neg_nonpos.mpr (by positivity))
  have hsub : {ω | u < max (-ν * Real.log (f ω)) (min b 1 * M ω)} ⊆
      {ω | f ω ≤ v} ∪ {ω | u / d < M ω} := by
    intro ω hω
    change u < max (-ν * Real.log (f ω)) (d * M ω) at hω
    rcases lt_max_iff.mp hω with hh | hh
    · left
      by_cases hp : 0 < f ω
      · apply (Real.log_le_iff_le_exp hp).mp
        rw [le_div_iff₀ hν]
        linarith
      exact (le_of_not_gt hp).trans hv.le
    · right
      exact (div_lt_iff₀ hd).mpr (hh.trans_eq (mul_comm _ _))
  have h₁ := hf v hv hv₁
  have he : v^ν = Real.exp (-u) := by
    rw [Real.rpow_def_of_pos hv]
    unfold v
    rw [Real.log_exp, div_mul_cancel₀ _ hν.ne']
  rw [he] at h₁
  have hi : 1 ≤ u/d := (le_div_iff₀ hd).mpr (by
    rw [one_mul]
    exact (min_le_right b 1).trans hu)
  have h₂ : P.real {ω | u/d < M ω} ≤ K * Real.exp (-u) := by
    have hm := hM _ hi
    have hk : 0 ≤ K := nonneg_of_mul_nonneg_left
      (measureReal_nonneg.trans hm) (Real.exp_pos _)
    refine hm.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hk)
    have hh := mul_le_mul_of_nonneg_right (min_le_left b 1)
      (zero_le_one.trans hi)
    rw [show min b 1 = d from rfl, mul_div_cancel₀ _ hd.ne'] at hh
    linarith
  rw [add_mul]
  exact (measureReal_mono hsub).trans
    ((measureReal_union_le _ _).trans (add_le_add h₁ h₂))

/-- For a coefficient κ f^p/M, one may take the negative moment of
order 1/(2(p/ν + 1/min(b,1))). Here ν controls small overlaps and b
controls large spatial costs. In the local spectrum bound, p = 3+η. -/
theorem negative_moment (hκ : 0 < κ) (hp : 0 < p)
    (hν : 0 < ν) (hb : 0 < b) (hA : 0 < A) (hK : 0 < K)
    (hmf : Measurable f) (hmM : Measurable M)
    (hpf : ∀ᵐ ω ∂P, 0 < f ω) (hpM : ∀ᵐ ω ∂P, 0 < M ω)
    (hf : ∀ u : ℝ, 0 < u → u ≤ 1 → P.real {ω | f ω ≤ u} ≤ A * u^ν)
    (hM : ∀ u : ℝ, 1 ≤ u → P.real {ω | u < M ω} ≤ K * Real.exp (-b*u)) :
    ∃ q : ℝ, 0 < q ∧ Integrable (fun ω => (κ * f ω^p / M ω)^(-q)) P := by
  let d := min b 1
  let Y (ω : Ω) := max (-ν * Real.log (f ω)) (d * M ω)
  have hy : Measurable Y := (hmf.log.const_mul _).max (hmM.const_mul _)
  have hi := CutScale.integrable_exp hy (add_pos hA hK) (joint_tail hν hb hf hM)
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  have hd : 0 < d := lt_min hb zero_lt_one
  let r := p/ν + d⁻¹
  let q := 1/(2*r)
  have hr : 0 < r := by unfold r; positivity
  have hq : 0 < q := by unfold q; positivity
  let F (ω : Ω) := Real.exp ((Real.log κ + p*Real.log (f ω) - Real.log (M ω)) * -q)
  have hm : Measurable F :=
    ((measurable_const.add (hmf.log.const_mul _)).sub hmM.log).mul_const _ |>.exp
  refine ⟨q,hq,?_⟩
  have hI : Integrable F P := by
    refine (hi.const_mul (Real.exp (Real.log κ * -q))).mono_nonneg
      hm.aestronglyMeasurable (Eventually.of_forall (fun _ => (Real.exp_pos _).le)) ?_
    filter_upwards [hpM] with ω hω
    have h₁ : -Real.log (f ω) ≤ Y ω / ν := by
      rw [le_div_iff₀ hν]
      exact le_trans (le_of_eq (by ring)) (le_max_left _ _)
    have h₂ : Real.log (M ω) ≤ Y ω / d := by
      have hz : M ω ≤ Y ω/d := (le_div_iff₀ hd).mpr
        ((mul_comm _ _).trans_le (le_max_right _ _))
      linarith [Real.log_le_sub_one_of_pos hω]
    have hz : -p*Real.log (f ω) + Real.log (M ω) ≤ r * Y ω := by
      unfold r
      rw [add_mul, div_mul_eq_mul_div, inv_mul_eq_div]
      have hh := mul_le_mul_of_nonneg_left h₁ hp.le
      rw [← mul_div_assoc] at hh
      linarith
    have eq : q*r = 1/2 := by unfold q; field_simp
    change F ω ≤ Real.exp _ * Real.exp _
    unfold F
    rw [← Real.exp_add, Real.exp_le_exp]
    have hh := mul_le_mul_of_nonneg_left hz hq.le
    rw [← mul_assoc,eq] at hh
    linarith
  apply hI.congr
  filter_upwards [hpf,hpM] with ω hfω hMω
  rw [Real.rpow_def_of_pos (by positivity : 0 < κ * f ω^p / M ω),
    Real.log_div (by positivity) hMω.ne',
    Real.log_mul hκ.ne' (by positivity), Real.log_rpow hfω]

end Slow

end Mbl.Limits
