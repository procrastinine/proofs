module

public import Kpz.Profile.WaveUniformRatios

/-!
# Summation down to the intermediate step

Starting at the short comparison step, square the step at each
iteration until the next square would pass the target. The remaining
interval has the same estimate as one full iteration.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory Filter
open scoped ENNReal Topology

namespace Kpz.Profile.UniformColour.Certificate

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω} {d n H x b u : ℝ}

lemma UnitPhase.sub {A B : Ω → ℂ} {ν : Measure Ω}
    (ha : UnitPhase ν A) (hb : UnitPhase ν B) : MemLp (A-B) 2 ν := by
  rw [show A-B = (1-B)-(1-A) by abel]
  exact hb.finite.sub ha.finite

lemma UnitPhase.triangle {A B C : Ω → ℂ} {ν : Measure Ω}
    (ha : UnitPhase ν A) (hb : UnitPhase ν B) :
    lpNorm (A-C) 2 ν ≤ lpNorm (A-B) 2 ν + lpNorm (B-C) 2 ν := by
  simpa only [sub_add_sub_cancel] using (lpNorm_add_le (g:=B-C) (ha.sub hb) (by norm_num))

namespace Angular

open Clock

private lemma adjacent_price (hh : 0 < H) (hu : H ≤ 1) :
    H^(2/5:ℝ)*(1.275/1*((2+2*(2/5))*(-log H)+log (45*1^2)+16)+0.55*1^(2+2:ℕ)) ≤
    4*(7-log H)*H^(2/5:ℝ) := by
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<45*1^2)
    (show (45:ℝ)*1^2 ≤ 10^2 by norm_num)
  rw [Real.log_pow] at hl
  push_cast at hl
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right
    (by norm_num at hl ⊢; linarith only [hl,log_ten_upper,Real.log_nonpos hh.le hu]) (by positivity)

lemma Law.adjacent (hl : Law D n) (hme : ∀ t, Measurable (D.p t)) (hn : Large n)
    (hx : x ∈ Icc (0:ℝ) 5) (b : ℝ)
    (hv : middleStep n ≤ u) (hp : H^2 ≤ u) (hu : u ≤ H) (hh : H ≤ 1/10^9) :
    lpNorm (centre D b H x - centre D b u x) 2 D.ν ≤ 4*(7-log H)*H^(2/5:ℝ) := by
  have hn₀ := hn.positive
  have hv₀ : 0 < middleStep n := by unfold middleStep; positivity
  have hu₀ := hv₀.trans_le hv
  have hh₀ := hu₀.trans_le hu
  let R := 1*H^(-(2/5:ℝ))
  have hr : Disk n H R := Disk.next hn (hv.trans hu) hh
  have hr₀ : 0 < R := by linarith only [hr.large]
  have hs : u/H ∈ Ioc (0:ℝ) 1 := ⟨by positivity,div_le_one_of_le₀ hu hh₀.le⟩
  have hm := hr.blocks hn hv (by norm_num : (45:ℝ) ≤ 100)
  have hm' : 21*R^2/H*(Weights.first (u/H)).mass ≤ 45*R^2/u := by
    have ht := Weights.first_mass hs
    rw [le_div_iff₀ hs.1] at ht
    simpa only [mul_div_cancel₀ _ hh₀.ne'] using
      mass (R:=R) (w:=Weights.first (u/H)) (k:=45) hh₀ hs.1 (by linarith only [ht])
  have ha := hl H R _ b x hh₀ hh hr.large hr.small hm hx _
    (Weights.first_valid ⟨hs.1,by linarith only [hs.2]⟩) hm'
  have hb := price (j:=2) (p:=2/5) (q:=2) (c:=1) (k:=45) (M:=45*R^2/u) hh₀
    (by norm_num) (by norm_num) (by positivity) (R:=R) rfl
    (by rw [Real.rpow_two]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) hp)
    (by norm_num) (Weights.first_drift
      (show (u/H)^2 ≤ 2 from (pow_le_one₀ hs.1.le hs.2).trans (by norm_num))
      ⟨by positivity,hr.small⟩)
  simp only [Weights.combination,Weights.first,pow_one,pow_zero,mul_one,
    mul_div_cancel₀ _ hh₀.ne'] at ha
  rw [ratio _ (measurable_centre hme _ _ _) (measurable_centre hme _ _ _)
    (norm_centre _ _ _ _)] at ha
  exact (ha.trans hb).trans (adjacent_price hh₀ (by linarith only [hh]))

private lemma budget (hp : 0 < H) (hh : H ≤ 1/10^9) :
    4*(7-log H)*H^(2/5:ℝ) + 4.1*(7-log (H^2))*(H^2)^(2/5:ℝ) ≤
      4.1*(7-log H)*H^(2/5:ℝ) := by
  have hq : H^(2/5:ℝ) ≤ 1/1000 := by
    apply le_of_pow_le_pow_left₀ (n:=5) (by norm_num) (by norm_num)
    rw [← Real.rpow_mul_natCast hp.le,show (2/5:ℝ)*(5:ℕ) = 2 by norm_num,Real.rpow_two]
    exact (pow_le_pow_left₀ hp.le hh _).trans (by norm_num)
  have hl := Real.log_nonpos hp.le (by linarith only [hh])
  have ht : (H^2)^(2/5:ℝ) = (H^(2/5:ℝ))^2 := by
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_natCast H,← Real.rpow_mul hp.le,mul_comm]
  rw [ht, Real.log_pow, pow_two (H^(2/5:ℝ))]
  push_cast
  have hu : 4.1*(7 - 2*log H)*H^(2/5:ℝ) ≤ 4.1*(7-2*log H)*(1/1000) :=
    mul_le_mul_of_nonneg_left hq (by linarith only [hl])
  rw [← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [hu,hl]) (by positivity)

lemma unit {u : ℝ} (hm : ∀ t, Measurable (D.p t)) (hs : ScaleLaw D)
    (hc : UnitCost D) (hx : x ∈ Icc (0:ℝ) 5) (b : ℝ) (hu : 0 < u)
    (hh : u ≤ 2/10^9) : UnitPhase D.ν (centre D b u x) :=
  centre_unit hm hs hc b hu hx.1 (by linarith only [mul_le_mul_of_nonneg_right hx.2 hu.le,hh])

lemma Law.chain (hl : Law D n) (hm : ∀ t, Measurable (D.p t)) (hs : ScaleLaw D)
    (hc : UnitCost D) (hn : Large n) (hx : x ∈ Icc (0:ℝ) 5) (b : ℝ)
    (k : ℕ) (hv : middleStep n ≤ H) (hh : H ≤ 1/10^9) (hk : H^(2^k:ℕ) ≤ middleStep n) :
    lpNorm (centre D b H x - centre D b (middleStep n) x) 2 D.ν ≤
      4.1*(7-log H)*H^(2/5:ℝ) := by
  have hn₀ := hn.positive
  have hv₀ : 0 < middleStep n := by unfold middleStep; positivity
  induction k generalizing H with
  | zero =>
    rw [pow_zero,pow_one] at hk
    have hp := hv₀.trans_le hv
    have hu := Real.log_nonpos hp.le (by linarith only [hh])
    rw [le_antisymm hk hv, sub_self,lpNorm_zero]
    exact mul_nonneg (by rw [← le_antisymm hk hv]; linarith only [hu]) (by positivity)
  | succ k ih =>
    have hp := hv₀.trans_le hv
    have ha := Real.log_nonpos hp.le (by linarith only [hh])
    rcases le_total (H^2) (middleStep n) with hh'|hh'
    · refine (hl.adjacent hm hn hx b le_rfl hh' hv hh).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith only [ha]) (by positivity)
    have hu := pow_le_of_le_one hp.le (by linarith only [hh]) (by norm_num : (2:ℕ) ≠ 0)
    rw [pow_succ',pow_mul] at hk
    refine (UnitPhase.triangle (unit hm hs hc hx b hp (by linarith only [hh]))
      (unit hm hs hc hx b (pow_pos hp 2) (by linarith only [hh,hu]))).trans ?_
    exact (add_le_add (hl.adjacent hm hn hx b hh' le_rfl hu hh)
      (ih hh' (hu.trans hh) hk)).trans (budget hp hh)

lemma Law.third (hl : Law D n) (hm : ∀ t, Measurable (D.p t)) (hs : ScaleLaw D)
    (hc : UnitCost D) (hd : Large d) (hn : d ≤ n) (hx : x ∈ Icc (0:ℝ) 5) (b : ℝ) :
    lpNorm (fitted D b (longStep d) x - centre D b (middleStep n) x) 2 D.ν ≤
      Price.third d := by
  let H := longStep d
  let w := H^(5/2:ℝ)
  have hg := hd.mono hn
  have hn₀ := hg.positive
  have hv₀ : 0 < middleStep n := by unfold middleStep; positivity
  have hh : 0 < H := hd.shift_range.1
  have hh' : H ≤ 1/10^9 := hd.shift_range.2
  have hw : w ≤ H := (steps hd hn).2
  have hw₀ : 0 < w := by unfold w; positivity
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hw₀.le
    (by linarith only [hh',hw])).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ) < 2))
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds hv₀)).exists
  have hc' := hl.chain hm hs hc hg hx b k (steps hd hn).1 (hw.trans hh') (le_of_lt hk)
  have hf : UnitPhase D.ν (fitted D b H x) := by
    have hu {s : ℝ} := unit (u:=s) hm hs hc hx b
    exact (((hu hh (by linarith only [hh'])).div
      (hu (by positivity) (by linarith only [hh',mul_le_mul_of_nonneg_left two.2 hh.le]))).pow 3).mul
      (hu (by positivity) (by linarith only [hh',mul_le_mul_of_nonneg_left three.2 hh.le]))
  refine (UnitPhase.triangle hf (unit hm hs hc hx b hw₀ (by linarith only [hh',hw]))).trans ?_
  refine (add_le_add (hl.short hm hd hn hx b) hc').trans (le_trans ?_ (Price.third_bound hd))
  apply add_le_add le_rfl
  rw [← Real.rpow_mul hd.shift_range.1.le,show (5/2:ℝ)*(2/5) = 1 by norm_num,
    Real.rpow_one,Real.log_rpow hd.shift_range.1]
  exact mul_le_mul_of_nonneg_right
    (by linarith only [log_step hd,hd.log_bound]) hh.le

end Angular

end Kpz.Profile.UniformColour.Certificate
