module

public import Kpz.Profile.WaveMomentumAttenuation

/-!
# Bounds for the two weights in a strip

The first weight is of order four in the distance to the origin. The
second is a derivative and has order five. A quadratic zero in the
width and another in the distance make the integrated loss of either
weight tend to zero.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Clock.Data

variable {e B : ℝ} {f g : ℝ × ℝ → ℝ}

def rowSize (z : ℝ × ℝ) := z.1^2 * (z.1^2+z.2^2)

lemma rowSize_nonneg (z : ℝ × ℝ) : 0 ≤ rowSize z := by unfold rowSize; positivity

private def kernel (e : ℝ) (z : ℝ × ℝ) :=
  (Icc e (2*e)).indicator (1 : ℝ → ℝ) z.1 * (1/(e+|z.2|)^2)

lemma strip_integral (he : 0 < e) :
    (∫ v : ℝ, 1/(e+|v|)^2) = 2/e := by
  let r := fun v : ℝ => 1/(e+v)^2
  let q := fun v : ℝ => v^(-2:ℝ)
  have hx : (∫ v : ℝ in Ioi 0, r v) = ∫ v in Ioi e, q v := by
    rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi,
      ← integral_add_left_eq_self ((Ioi e).indicator q) e]
    apply integral_congr_ae
    filter_upwards with v
    by_cases hv : 0 < v
    · rw [Set.indicator_of_mem hv,Set.indicator_of_mem (show e+v ∈ Ioi e by simp [hv])]
      dsimp only [r,q]
      rw [Real.rpow_neg (by positivity : 0 ≤ e+v),Real.rpow_two,one_div]
    simp [Set.indicator,hv]
  rw [integral_comp_abs (f := r),hx]
  unfold q
  rw [integral_Ioi_rpow_of_lt (by norm_num) he,show (-2+1:ℝ) = -1 by norm_num,
    Real.rpow_neg_one]
  ring

private lemma kernel_integral (he : 0 < e) :
    (∫ z, kernel e z ∂volume.prod volume) = 2 := by
  unfold kernel
  rw [integral_prod_mul ((Icc e (2*e)).indicator (1 : ℝ → ℝ)) (fun v : ℝ => 1/(e+|v|)^2),integral_indicator_one measurableSet_Icc,volume_real_Icc,strip_integral he,
    max_eq_left (show 0 ≤ 2*e-e by linarith)]
  field_simp
  ring

/-- The bound on each weight is required only in its support. -/
structure StripPair (e B : ℝ) (f g : ℝ × ℝ → ℝ) : Prop where
  positive : 0 < e
  small : e ≤ 1
  bound : 0 ≤ B
  first : Measurable f
  second : Measurable g
  off : ∀ z, z.1 ∉ Icc e (2*e) → f z = 0 ∧ g z = 0
  size : ∀ z, z.1 ∈ Icc e (2*e) →
    |f z| ≤ B/(e+|z.2|)^4 ∧ |g z| ≤ B/(e+|z.2|)^5

namespace StripPair

variable (h : StripPair e B f g)
include h

private lemma envelope (x t : ℝ) (z : ℝ × ℝ) (hz : z.1 ∈ Icc e (2*e)) :
    |-x*f z+t*g z| ≤ (|x|+|t|)*B / (e*(e+|z.2|)^4) := by
  have he := h.positive
  have hb := h.bound
  have h₁ : |f z| ≤ B / (e*(e+|z.2|)^4) :=
    (h.size z hz).1.trans (div_le_div_of_nonneg_left hb (by positivity)
      (mul_le_of_le_one_left (by positivity) h.small))
  have h₂ : |g z| ≤ B / (e*(e+|z.2|)^4) := by
    refine (h.size z hz).2.trans (div_le_div_of_nonneg_left hb (by positivity) ?_)
    rw [show (e+|z.2|)^5 = (e+|z.2|)*(e+|z.2|)^4 by ring]
    gcongr
    simp
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_neg,mul_div_assoc,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
    (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))

theorem integrable (x t : ℝ) :
    Integrable (fun z => -x*f z + t*g z) (volume.prod volume) := by
  have he := h.positive
  have hb := h.bound
  have hi := Integrable.of_integral_ne_zero ((kernel_integral he).trans_ne (by norm_num))
  refine (hi.const_mul ((|x|+|t|)*B/e^3)).mono'
    ((h.first.const_mul (-x)).add (h.second.const_mul t)).aestronglyMeasurable
    (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,kernel]
  by_cases hz : z.1 ∈ Icc e (2*e)
  · refine (h.envelope x t z hz).trans ?_
    rw [Set.indicator_of_mem hz,Pi.one_apply,one_mul,div_mul_div_comm,mul_one]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    calc
      _ = e * e^2 * (e+|z.2|)^2 := by ring
      _ ≤ e * (e+|z.2|)^2 * (e+|z.2|)^2 := by gcongr; simp
      _ = _ := by ring
  simp [Set.indicator_of_notMem hz,(h.off z hz).1,(h.off z hz).2]

theorem weighted (x t : ℝ) :
    let w := fun z => |-x*f z + t*g z| * rowSize z
    Integrable w (volume.prod volume) ∧
      (∫ z, w z ∂volume.prod volume) ≤ 32*(|x|+|t|)*B*e := by
  intro w
  have he := h.positive
  have hb := h.bound
  let L := 16*(|x|+|t|)*B*e
  have hi := (Integrable.of_integral_ne_zero
    ((kernel_integral he).trans_ne (by norm_num))).const_mul L
  have hn (z : ℝ × ℝ) : 0 ≤ w z := mul_nonneg (abs_nonneg _) (rowSize_nonneg z)
  have hm : Measurable w :=
    (continuous_abs.measurable.comp ((h.first.const_mul (-x)).add (h.second.const_mul t))).mul
      (by unfold rowSize; fun_prop)
  have hw (z : ℝ × ℝ) : w z ≤ L*kernel e z := by
    unfold w kernel
    by_cases hz : z.1 ∈ Icc e (2*e)
    · have hq : z.1^2 ≤ (2*e)^2 := pow_le_pow_left₀ (he.le.trans hz.1) hz.2 _
      have hr : rowSize z ≤ 16*e^2 * (e+|z.2|)^2 := by
        have hq' : z.1^2 + z.2^2 ≤ 4 * (e+|z.2|)^2 := by
          nlinarith only [hq,sq_abs z.2,sq_nonneg z.2,mul_nonneg he.le (abs_nonneg z.2)]
        unfold rowSize
        apply (mul_le_mul hq hq' (by positivity) (by positivity)).trans_eq
        ring
      refine (mul_le_mul (h.envelope x t z hz) hr (rowSize_nonneg z) (by positivity)).trans_eq ?_
      rw [Set.indicator_of_mem hz,Pi.one_apply,one_mul]
      dsimp [L]
      field_simp
    simp [Set.indicator_of_notMem hz,(h.off z hz).1,(h.off z hz).2]
  have hw' : Integrable w (volume.prod volume) :=
    hi.mono' hm.aestronglyMeasurable (.of_forall fun z => by rw [Real.norm_of_nonneg (hn z)]; exact hw z)
  refine ⟨hw',(integral_mono hw' hi hw).trans_eq ?_⟩
  rw [integral_const_mul,kernel_integral he]
  dsimp [L]
  ring

theorem loss {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {ν : Measure Ω} [SFinite ν]
    {F : Ω → ι → ℝ × ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ i, Measurable (fun z : Ω × (ℝ × ℝ) => F z.1 i z.2))
    (hu : ∀ y i z, ‖F y i z‖ = 1)
    (hr : ∀ i z, z.1 ∈ Icc e (2*e) → Integrable (fun y => 1-(F y i z).re) ν ∧
      (∫ y, 1-(F y i z).re ∂ν) ≤ M*rowSize z) (x t : ℝ) :
    let a := fun y => attenuation (volume.prod volume) (fun z => -x*f z+t*g z) (F y)
    Integrable a ν ∧
      (∫ y, a y ∂ν) ≤ (Fintype.card ι:ℝ) * (M * (32*(|x|+|t|)*B*e)) := by
  intro a
  obtain ⟨hi,hb⟩ := h.weighted x t
  have hg : Integrable (fun z => |-x*f z+t*g z| * (M*rowSize z)) (volume.prod volume) := by
    simp_rw [mul_left_comm _ M]
    exact hi.const_mul M
  have hv : ∀ i, ∀ᵐ z ∂volume.prod volume, -x*f z+t*g z ≠ 0 →
      Integrable (fun y => 1-(F y i z).re) ν ∧
        (∫ y, 1-(F y i z).re ∂ν) ≤ M*rowSize z := by
    refine fun i => .of_forall fun z hz => hr i z ?_
    by_contra hf
    exact hz (by simp [(h.off z hf).1,(h.off z hf).2])
  obtain ⟨hi',hl⟩ := attenuation_bound ((h.first.const_mul (-x)).add
      (h.second.const_mul t)) hm hu hg hv
  refine ⟨hi',hl.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  simp_rw [mul_left_comm _ M,integral_const_mul]
  exact mul_le_mul_of_nonneg_left hb hM

end StripPair
end Kpz.Profile.UniformColour.Certificate.Clock.Data
