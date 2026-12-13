module

public import Kpz.Profile.WaveUniformChain
public import Kpz.Profile.WaveUniformIntermediate

/-!
# Transfer through three common rectangular measurements

A comparison dimension fixes all three measurements. Every larger
dimension uses exactly the same steps, so its variance may be compared
with the same linear combination of three covariances.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory
open scoped ENNReal

namespace Kpz.Profile.UniformColour.Certificate

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω} {d n e x : ℝ}

def threeHeights (Z : ℝ → ℝ → ℝ) (H x : ℝ) :=
  3*Z H x - 3*Z (H*√2) x + Z (H*√3) x

namespace Price

variable {V w v B C A : ℝ}

lemma square_difference (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hd : |V-v^2| ≤ C) (he : |v-w| ≤ B) :
    |v^2-w^2| ≤ 2*B*√(V+C)+B^2 := by
  have hp : 0 ≤ B := (abs_nonneg _).trans he
  have hl : v^2 ≤ V+C := by linarith only [(abs_le.mp hd).1]
  have hs : v ≤ √(V+C) := Real.le_sqrt_of_sq_le hl
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg hv hw),mul_comm (v+w)]
  refine (mul_le_mul he (show v+w ≤ 2*√(V+C)+B by
    linarith only [(abs_le.mp he).1,hs]) (add_nonneg hv hw) hp).trans ?_
  apply le_of_eq
  ring

lemma collapse (hd : Large d) (he : 0 ≤ e) (hp : total d e ≤ 0.00155)
    (hv : 0 ≤ V) (hw : 0 ≤ v) (hu : v ≤ 3.045 ∨ (e = 0.02 ∧ v ≤ 6.245))
    (hV : |V-w| ≤ height d e + 2*phase d*√(V+clock d)+(phase d)^2)
    (hv' : |v-w| ≤ height d e + 2*phase d*√(v+clock d)+(phase d)^2) :
    |V-v| ≤ total d e := by
  let A := height d e
  let B := phase d
  let u := √(V+clock d)
  let t := √(v+clock d)
  obtain ⟨hc,ha,hb,hf,hs⟩ := nonneg hd he
  have hA : A ≤ 0.001 := by unfold A; unfold total at hp; linarith only [hp,hb,mul_nonneg he hb]
  have hB : B ≤ 0.001 := by unfold B; unfold total at hp; linarith only [hp,ha,mul_nonneg he hb]
  have hC : clock d ≤ 0.001 := by
    have hg := hd.positive
    unfold A height lengthError at hA
    linarith only [hA,sq_nonneg (first d),mul_nonneg hf hs,
      show 0 ≤ e*d^(-(1/54:ℝ)) by positivity]
  have ht : 2*t ≤ 3.5+100*e := by
    rcases hu with hu|⟨hu,hv'⟩
    · have h : t ≤ 1.75 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hu,hC]⟩
      linarith only [he,h]
    have h : t ≤ 2.5 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hv',hC]⟩
    linarith only [hu,h]
  have h₁ : |V-v| ≤ 2*A+2*B*(u+t)+2*B^2 := by
    rw [abs_sub_comm v] at hv'
    unfold A B u t
    linarith only [hV,hv',abs_sub_le V w v]
  have h₂ : u+t ≤ 3.55+100*e := by
    by_contra! hh
    have hu' : 0.05 ≤ u-t := by linarith only [ht,hh]
    have heq : V-v=(u-t)*(u+t) := by
      rw [mul_comm,← sq_sub_sq]
      unfold u t
      rw [Real.sq_sqrt (add_nonneg hv hc),Real.sq_sqrt (add_nonneg hw hc)]
      ring
    have hlo := (abs_le.mp h₁).2
    rw [heq] at hlo
    have hs' : 0 ≤ u+t := by linarith only [hh,he]
    linarith only [hlo,hA,hh,he,mul_le_mul_of_nonneg_right hu' hs',
      mul_le_mul_of_nonneg_right hB hs',pow_le_pow_left₀ hb hB 2]
  change _ ≤ 2*A+(7.2+200*e)*B
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hb,mul_le_mul_of_nonneg_left hB hb,hb]

lemma along (hd : Large d) (he : 0 ≤ e) (hp : total d e ≤ 0.00155)
    (hv : 0 ≤ V) (hw : w ≤ 7)
    (hV : |V-w| ≤ height d e + 2*phase d*√(V+clock d)+(phase d)^2) :
    |V-w| ≤ total d e := by
  obtain ⟨hc,ha,hb,hf,hs⟩ := nonneg hd he
  have hA : height d e ≤ 0.001 := by unfold total at hp; linarith only [hp,hb,mul_nonneg he hb]
  have hB : phase d ≤ 0.001 := by unfold total at hp; linarith only [hp,ha,mul_nonneg he hb]
  have hC : clock d ≤ 0.001 := by
    have hg := hd.positive
    unfold height lengthError at hA
    linarith only [hA,sq_nonneg (first d),mul_nonneg hf hs,
      show 0 ≤ e*d^(-(1/54:ℝ)) by positivity]
  have ht : √(V+clock d) ≤ 3 := by
    by_contra! h
    have hu := mul_le_mul_of_nonneg_right hB (Real.sqrt_nonneg (V+clock d))
    have hl := mul_le_mul_of_nonneg_right h.le (Real.sqrt_nonneg (V+clock d))
    rw [Real.mul_self_sqrt (add_nonneg hv hc)] at hl
    linarith only [(abs_le.mp hV).2,hw,hA,hC,hl,hu,h,pow_le_pow_left₀ hb hB 2]
  unfold total
  linarith only [hV,ha,hb,mul_nonneg he hb,mul_le_mul_of_nonneg_left ht hb,mul_le_mul_of_nonneg_left hB hb]

end Price

open Angular Clock

/-- Only the squared distances at the first step are needed for comparison. -/
def Clock.FirstStep (D : Cut Ω) (n : ℝ) : Prop :=
  ∀ x ∈ Icc (0:ℝ) 5, |D.limitNorm x ^ 2 - D.norm (fineStep n) x ^ 2| ≤ Price.clock n

theorem Clock.Data.accurate (h : Clock.Data D n) (hd : Large n) (hf : D.Finite) :
    Clock.FirstStep D n :=
  fun x _ => h.first_step hd hf x

theorem comparison (hm : ∀ t, Measurable (D.p t)) (hf : D.Finite) (hD : Clock.FirstStep D n)
    (hs : ScaleLaw D) (hc : UnitCost D) (hi : Segment.IntermediateLaw D n) (hcell : Segment.CellControl D n)
    (hl : Angular.Law D n) (hd : Large d) (hn : d ≤ n) (hx : x ∈ Icc (0:ℝ) 5)
    {Z : ℝ → ℝ → ℝ}
    (hz : ∀ u ∈ Icc (longStep d) (longStep d*√3),
      |rectangle D u x-Z u x| ≤ Price.lengthError d e) :
    |D.limitNorm x ^ 2-threeHeights Z (longStep d) x| ≤
      Price.height d e + 2*Price.phase d*√(D.limitNorm x ^ 2+Price.clock d)+(Price.phase d)^2 := by
  let b := middleStep n/2
  let H := longStep d
  have hg := hd.mono hn
  have hp : 0 < H := hd.shift_range.1
  have hq : H ≤ 1/10^9 := hd.shift_range.2
  have h₁ := unit hm hs hc hx b hp (by linarith only [hq])
  have h₂ := unit hm hs hc hx b (show 0 < H*√2 by positivity)
    (by linarith only [hq,mul_le_mul_of_nonneg_left two.2 hp.le])
  have h₃ := unit hm hs hc hx b (show 0 < H*√3 by positivity)
    (by linarith only [hq,mul_le_mul_of_nonneg_left three.2 hp.le])
  have hw : UnitPhase D.ν (fitted D b H x) := (((h₁.div h₂).pow 3).mul h₃)
  have hu := UnitPhase.combine h₁ h₂ h₃ (hl.first hd hn hx b) (hl.second hd hn hx b)
  have hv₀ : 0 < middleStep n := by have := hg.positive; unfold middleStep; positivity
  have hv := unit hm hs hc hx b hv₀ (by
    linarith only [(steps hd hn).1,(steps hd hn).2,hd.shift_range.2])
  have hm' : Price.intermediate n ≤ Price.intermediate d :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hd.positive hn (by norm_num)) (by norm_num)
  have h₄ : |lpNorm (1-fitted D b H x) 2 D.ν - D.norm (fineStep n) x| ≤ Price.phase d := by
    obtain ⟨hb,hb'⟩ := base_cost hm hf hg x
    rw [← hb']
    refine (lp_variation hw.finite hb).trans ((hw.triangle hv).trans (add_le_add
      (hl.third hm hs hc hd hn hx b) ?_))
    rw [lpNorm_sub_comm]
    exact (hi.estimate hcell hg hx).trans hm'
  have h₅ : |D.limitNorm x ^ 2 - D.norm (fineStep n) x ^ 2| ≤ Price.clock d :=
    (hD x hx).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hd.positive hn (by norm_num)) (by norm_num))
  rw [abs_sub_comm] at h₄
  have h₆ := Price.square_difference lpNorm_nonneg lpNorm_nonneg h₅ h₄
  have hh : H ≤ H*√3 := le_mul_of_one_le_right hp.le three.1
  have hr (u : ℝ) (hr' : u ∈ Icc H (H*√3)) :
      |lpNorm (1-centre D b u x) 2 D.ν^2-Z u x| ≤ Price.lengthError d e := by
    have hs' : u ≤ 2/10^9 := by linarith only [hr'.2,hq,mul_le_mul_of_nonneg_left three.2 hp.le]
    rw [← rectangle_eq hm hs hc b (hp.trans_le hr'.1) hx.1
      (by linarith only [mul_le_mul_of_nonneg_right hx.2 (hp.le.trans hr'.1),hs'])]
    exact hz u hr'
  have hy₁ := hr H ⟨le_rfl,hh⟩
  have hy₂ := hr (H*√2) ⟨le_mul_of_one_le_right hp.le two.1,
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by norm_num)) hp.le⟩
  have hy₃ := hr (H*√3) ⟨hh,le_rfl⟩
  change |D.limitNorm x^2-threeHeights Z H x| ≤ _
  unfold Price.height threeHeights
  unfold fitted at h₆
  unfold Cut.norm at h₅
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h₅).1,(abs_le.mp h₅).2,
    (abs_le.mp h₆).1,(abs_le.mp h₆).2,(abs_le.mp hy₁).1,(abs_le.mp hy₁).2,
    (abs_le.mp hy₂).1,(abs_le.mp hy₂).2,(abs_le.mp hy₃).1,(abs_le.mp hy₃).2,
    (abs_le.mp hu).1,(abs_le.mp hu).2]

end Kpz.Profile.UniformColour.Certificate
