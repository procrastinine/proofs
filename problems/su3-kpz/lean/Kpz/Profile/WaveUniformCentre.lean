module

public import Kpz.Profile.WaveUniformDilation

/-!
# An effective comparison at separated finite steps

The centred weights make it possible to use radius `H^(-2/5)` in
the disk estimate. The linear drift is independent of the step,
and each of the two changes in scale is bounded by a constant
times the step itself.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile.UniformColour.Certificate

variable {R H u x b z d : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω}

private lemma radius_bounds (hH : 0 < H) (hH' : H ≤ 1/10000)
    (hr : R = H^(-(2/5:ℝ))) :
    1 ≤ R ∧ R*H ≤ 1/100 ∧ R*H ≤ H^(2/5:ℝ) ∧
      R^2 * (R*H)^2 = H^(2/5:ℝ) ∧ H ≤ H^(2/5:ℝ)/100 := by
  have h₁ : H ≤ 1 := by linarith only [hH']
  have hs : 1 ≤ R := by
    rw [hr,← Real.rpow_zero H]
    exact Real.rpow_le_rpow_of_exponent_ge hH h₁ (by norm_num)
  have h₂ : R*H = H^(3/5:ℝ) := by
    rw [hr,← Real.rpow_add_one hH.ne']
    norm_num
  have h₃ : R*H ≤ 1/100 := by
    have hh : (R*H)^2 ≤ H := by
      rw [h₂,← Real.rpow_mul_natCast hH.le]
      refine (Real.rpow_le_rpow_of_exponent_ge hH h₁
        (by norm_num : (1:ℝ) ≤ 3/5*(↑(2:ℕ):ℝ))).trans_eq (Real.rpow_one _)
    nlinarith only [hh,hH']
  refine ⟨hs,h₃,?_,?_,?_⟩
  · rw [h₂]
    exact Real.rpow_le_rpow_of_exponent_ge hH h₁ (by norm_num)
  · rw [h₂,hr,← Real.rpow_mul_natCast hH.le,← Real.rpow_mul_natCast hH.le,
      ← Real.rpow_add hH]
    norm_num
  · rw [hr,Real.rpow_neg hH.le,inv_mul_le_iff₀ (by positivity)] at h₃
    linarith only [h₃]

private lemma adjusted_bound {l v : ℝ} (hl : 10 ≤ l) (hH : 0 < H)
    (hH' : H ≤ 1/10000) (hr : R = H^(-(2/5:ℝ))) :
    4/R * (40*l + R^2*(400*(R*(R*H)^2+H)) + 16*R*v) ≤
      480*l*H^(2/5:ℝ) + 64*v := by
  obtain ⟨hR,_,ht,ht',_⟩ := radius_bounds hH hH' hr
  have hR' : 0 < R := by linarith only [hR]
  have he : 1/R = H^(2/5:ℝ) := by rw [hr,Real.rpow_neg hH.le,one_div,inv_inv]
  rw [show 4/R * (40*l + R^2*(400*(R*(R*H)^2+H)) + 16*R*v) =
      160*l*(1/R)+1600*(R^2*(R*H)^2 + R*H)+64*v by field_simp; ring,he,ht']
  linarith only [ht,mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ H^(2/5:ℝ))]

private lemma undo_dilation {l T U V v : ℝ} (hH : 0 < H) (hH' : H ≤ 1/10000)
    (hu : 0 < u) (hu' : u ≤ H) (hx : x ∈ Icc (0:ℝ) 5)
    (hl : 10 ≤ l) (hv : 0 ≤ v) (hU : 0 ≤ U) (hU' : U ≤ 1000*l)
    (hT : H ≤ T/100)
    (hc : |dilation x u*U - dilation x H*V| ≤ 480*l*T + 64*v) :
    |U-V| ≤ (10:ℝ)^3*l*T + 100*v := by
  have ha (t : ℝ) (hp : 0 < t) (hh : t ≤ H) :
      1-5*H/2 ≤ dilation x t ∧ dilation x t ≤ 1 :=
    ⟨by linarith only [(dilation_change hx.1 hp.le).2.1,
      mul_le_mul hx.2 hh hp.le (by norm_num : (0:ℝ) ≤ 5)],dilation_le hx.1 hp.le⟩
  obtain ⟨hs,hs'⟩ := ha H hH le_rfl
  obtain ⟨ht,ht'⟩ := ha u hu hu'
  have hb : |dilation x H - dilation x u| ≤ 5*H/2 := by
    rw [abs_le]
    constructor <;> linarith only [hs,hs',ht,ht']
  have he : dilation x H * |U-V| ≤ 5*H/2 * (1000*l) + (480*l*T+64*v) := by
    rw [← abs_of_pos (dilation_pos hx.1 hH.le)]
    rw [← abs_mul, mul_sub]
    apply (abs_sub_le _ (dilation x u * U) _).trans
    rw [← sub_mul,abs_mul,abs_of_nonneg hU]
    exact add_le_add (mul_le_mul hb hU' hU (by positivity)) hc
  have hh := mul_le_mul_of_nonneg_right (by linarith only [hs,hH'] : 9/10 ≤ dilation x H)
    (abs_nonneg (U-V))
  linarith only [he,hh,mul_le_mul_of_nonneg_left hT (by linarith only [hl] : 0 ≤ l),
    mul_nonneg (by linarith only [hl] : 0 ≤ l) (by linarith only [hT,hH] : 0 ≤ T),hv]

/-- Compare the two unshifted cut norms by translating and rescaling
the arguments before applying the disk bound. -/
theorem centred (hm : ∀ t, Measurable (D.p t)) (hl : ScaleLaw D) (hf : D.Finite)
    (hg : DiskLaw D d) (hd : Large d) (hu : middleStep d ≤ H) (hH : H ≤ 1/10000)
    (hx : x ∈ Icc (0:ℝ) 5) :
    |D.norm (middleStep d) x - D.norm H x| ≤
      (10:ℝ)^3 * log (2*d) * H^(2/5:ℝ) + 100*d^(-(1/4:ℝ)) := by
  have hp := hd.positive
  have hv : 0 < middleStep d := by unfold middleStep; positivity
  have hH' := hv.trans_le hu
  have hlog : 10 ≤ log (2*d) := by
    linarith only [hd.log_bound,Real.log_le_log hp (show d ≤ 2*d by linarith only [hp])]
  obtain ⟨hr,hr',_,_,hT⟩ := radius_bounds hH' hH rfl
  refine undo_dilation hH' hH hv hu hx hlog (by positivity) lpNorm_nonneg
    (middle_norm hm hf hg hd (hu.trans hH) hx) hT ?_
  exact (adjusted hm hl hf hg hv hu hH hx hr hr').trans (adjusted_bound hlog hH' hH rfl)

end Kpz.Profile.UniformColour.Certificate
