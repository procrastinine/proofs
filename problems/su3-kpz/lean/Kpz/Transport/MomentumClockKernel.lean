import Kpz.Transport.MomentumEarly
import Kpz.Transport.MomentsLower
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Averaging the oscillatory charge kernel gives a uniform positive lower bound,
which turns a low-frequency first moment into a bound at every observation time. -/
noncomputable section
open Matrix Real MeasureTheory Set Filter
open scoped Topology
namespace Kpz.Transport

open Kpz.Fibre Kpz.Setting
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

private def osc (t ω : ℝ) := 1-cos (t*ω)
private def cap (T ω : ℝ) := min (T^2*ω^2) 1

private lemma cap_nonneg (T ω : ℝ) : 0 ≤ cap T ω := le_min (by positivity) zero_le_one
private lemma osc_nonneg (t ω : ℝ) : 0 ≤ osc t ω := sub_nonneg.mpr (cos_le_one _)

private lemma osc_clock {T : ℝ} (hT : 0 < T) (ω : ℝ) :
    T/200*cap T ω ≤ ∫ t in Ioc 0 T, osc t ω := by
  have ht : IntegrableOn (fun t => osc t ω) (Ioc 0 T) :=
    (show Continuous (fun t => osc t ω) by unfold osc; fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  by_cases h : |ω| * T ≤ 2
  · let l := T^2*ω^2/40
    have hs : Ioc (T/4) (T/2) ⊆ Ioc 0 T := Ioc_subset_Ioc (by linarith) (by linarith)
    have hl (t : ℝ) (ht : t ∈ Ioc (T/4) (T/2)) : l ≤ osc t ω := by
      have ht0 : 0 < t := by linarith [ht.1]
      have hy : |t*ω| ≤ 1 := by
        rw [abs_mul, abs_of_pos ht0]
        nlinarith only [mul_le_mul_of_nonneg_right ht.2 (abs_nonneg ω), h]
      have hlow := cosine_quadratic_lower hy
      have hx := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity : 0 ≤ T/4) ht.1.le 2)
        (sq_nonneg ω)
      dsimp [l,osc]; nlinarith [sq_nonneg (t*ω)]
    have he : ∫ _ : ℝ in Ioc (T/4) (T/2), l = T/4*l := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, max_eq_left (by linarith)]; ring
    have hpart := setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
      (ht.mono_set hs) measurableSet_Ioc hl
    rw [he] at hpart
    have hall := setIntegral_mono_set ht (ae_of_all _ fun _ => osc_nonneg _ ω)
      (ae_of_all _ fun _ hx => hs hx)
    apply le_trans _ (hpart.trans hall)
    have hc := mul_le_mul_of_nonneg_left (min_le_left (T^2*ω^2) 1) (show 0 ≤ T/200 by positivity)
    dsimp [l,cap]; nlinarith [mul_nonneg (mul_nonneg hT.le (sq_nonneg T)) (sq_nonneg ω)]
  · have hn : ω ≠ 0 := by intro hz; simp [hz] at h
    have hi : ∫ t in Ioc 0 T, cos (t*ω) = ω⁻¹ * sin (T*ω) := by
      rw [← intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_comp_mul_right cos hn,
        integral_cos]; simp
    have hc : IntegrableOn (fun t => cos (t*ω)) (Ioc 0 T) :=
      (show Continuous (fun t => cos (t*ω)) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    unfold osc
    rw [integral_sub (integrableOn_const measure_Ioc_lt_top.ne) hc, hi, setIntegral_const,
      smul_eq_mul, Real.volume_real_Ioc, sub_zero, max_eq_left hT.le, mul_one]
    have hsin : ω⁻¹ * sin (T*ω) ≤ |ω|⁻¹ := by
      apply (le_abs_self _).trans
      rw [abs_mul, abs_inv]; exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)
    have hw : |ω|⁻¹ ≤ T/2 := by
      rw [← one_div, div_le_iff₀ (abs_pos.mpr hn)]; linarith [lt_of_not_ge h]
    have hcap := mul_le_mul_of_nonneg_left (min_le_right (T^2*ω^2) 1) (show 0 ≤ T/200 by positivity)
    dsimp [cap]; linarith

private lemma cap_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (T : ℝ) : Integrable (cap T) μ :=
  (integrable_const (1:ℝ)).mono' (by unfold cap; fun_prop)
    (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (cap_nonneg _ _)]; exact min_le_right _ _)

end Kpz.Transport

namespace Kpz.LaxChain

open Kpz.Transport

variable {c : LConsts} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The time average `A(k,T) = T⁻¹ ∫_0^T (1 - C(k,t)) dt` of the Fourier departure. -/
def LChain.averageDeparture (X : LChain c H) (k T : ℝ) : ℝ := (∫ t in Ioc 0 T, (1 - Ckt X k t)) / T

private lemma average_cap (X : LChain c H) (k : ℝ) {T : ℝ} (hT : 0 < T) :
    (∫ ω, cap T ω ∂X.S k)/200 ≤ X.averageDeparture k T := by
  haveI := X.S_prob k
  have hrep (t : ℝ) : 1 - Ckt X k t = ∫ ω, osc t ω ∂X.S k := by
    simpa only [osc, mul_comm t] using one_sub_Ckt_eq X k t
  let ν := volume.restrict (Ioc 0 T)
  letI : IsFiniteMeasure ν := ⟨by simpa [ν] using (measure_Ioc_lt_top (μ:=volume) (a:=0) (b:=T))⟩
  have hint : Integrable (Function.uncurry osc) (ν.prod (X.S k)) :=
    (integrable_const (2:ℝ)).mono' (by unfold osc Function.uncurry; fun_prop)
      (ae_of_all _ fun p => by
        change ‖1-cos (p.1*p.2)‖ ≤ 2
        rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
        linarith [Real.neg_one_le_cos (p.1*p.2)])
  have he : ∫ t in Ioc 0 T, (1 - Ckt X k t) = ∫ ω, (∫ t in Ioc 0 T, osc t ω) ∂X.S k := by
    calc _ = ∫ t in Ioc 0 T, (∫ ω, osc t ω ∂(X.S k)) := integral_congr_ae (ae_of_all _ hrep)
         _ = _ := integral_integral_swap hint
  rw [LChain.averageDeparture, le_div_iff₀ hT, he]
  have H := integral_mono ((cap_integrable (X.S k) T).const_mul (T/200))
    hint.integral_prod_right (osc_clock hT)
  rw [integral_const_mul] at H
  change T/200*(∫ ω, cap T ω ∂X.S k) ≤ ∫ ω, (∫ t in Ioc 0 T, osc t ω) ∂X.S k at H
  linarith

/-- A low-frequency first moment gives a time-average lower bound uniform in time. -/
theorem clock_of_first (X : LChain c H)
    {k T m h : ℝ} (hT : 0 < T) (hm : 0 < m) (hh : 0 < h)
    (hfloor : m ≤ ∫ ω in {ω : ℝ | 0 < |ω| ∧ |ω| < h}, |ω| ∂X.S k) :
    min (T^2*m/2) h⁻¹ * m/400 ≤ X.averageDeparture k T := by
  let μ := X.S k
  letI : IsProbabilityMeasure μ := X.S_prob k
  let B := {ω : ℝ | 0 < |ω| ∧ |ω| < h}
  let a := min (T^2*m/2) h⁻¹
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have hi : Integrable abs μ := integrable_abs_of_ward (X.I_univ k) (X.ward k)
  have hB : MeasurableSet B := by
    change MeasurableSet ({ω : ℝ | 0 < |ω|} ∩ {ω : ℝ | |ω| < h})
    exact (measurableSet_lt measurable_const continuous_abs.measurable).inter
      (measurableSet_lt continuous_abs.measurable measurable_const)
  have hp (ω : ℝ) (hω : ω ∈ B) : a*|ω| ≤ a*(m/2)+cap T ω := by
    by_cases he : |ω| ≤ m/2
    · linarith [mul_le_mul_of_nonneg_left he ha.le, cap_nonneg T ω]
    have hq : a*|ω| ≤ cap T ω := by
      apply le_min
      · have H := mul_le_mul_of_nonneg_right (min_le_left (T^2*m/2) h⁻¹) (abs_nonneg ω)
        have H' := mul_le_mul_of_nonneg_left (le_of_not_ge he) (sq_nonneg T)
        have H'' := mul_le_mul_of_nonneg_right H' (abs_nonneg ω)
        dsimp [a]; nlinarith only [H,H'',sq_abs ω]
      · have H := mul_le_mul_of_nonneg_right (min_le_right (T^2*m/2) h⁻¹) (abs_nonneg ω)
        have H' := mul_le_mul_of_nonneg_left hω.2.le (inv_pos.mpr hh).le
        dsimp [a]; linarith [inv_mul_cancel₀ hh.ne']
    linarith [mul_nonneg ha.le (half_pos hm).le]
  have hk := cap_integrable μ T
  have H := setIntegral_mono_on (hi.const_mul a).integrableOn
    ((integrable_const (a*(m/2))).add hk).integrableOn hB hp
  simp only [Pi.add_apply] at H
  rw [integral_const_mul, integral_add (integrable_const _) hk.integrableOn,
    setIntegral_const, smul_eq_mul] at H
  have H' := mul_le_of_le_one_left (mul_nonneg ha.le (half_pos hm).le) (measureReal_le_one (μ:=μ) (s:=B))
  have H'' := setIntegral_le_integral (s:=B) hk (ae_of_all _ (cap_nonneg T))
  have Hl := mul_le_mul_of_nonneg_left hfloor ha.le
  have Hav := average_cap X k hT
  change a*m/400 ≤ _
  change a*m ≤ a*∫ ω in B, |ω| ∂μ at Hl
  change (∫ ω, cap T ω ∂μ)/200 ≤ _ at Hav
  linarith

end Kpz.LaxChain

namespace Kpz.Transport

open Kpz.Setting Kpz.LaxChain

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

lemma averageDeparture_eq {c : LConsts} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (X : LChain c H) (hct : X.ct = ct q) (k T : ℝ) :
    averageDeparture q k T = X.averageDeparture k T := by
  simp only [averageDeparture, LChain.averageDeparture, departure, LaxChain.Ckt, hct]

/-- A low-frequency first moment gives a time-average lower bound uniform in time. -/
theorem clock_of_first (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    {k T m h : ℝ} (hT : 0 < T) (hm : 0 < m) (hh : 0 < h)
    (hfloor : m ≤ ∫ ω in {ω : ℝ | 0 < |ω| ∧ |ω| < h}, |ω| ∂Sk q k) :
    min (T^2*m/2) h⁻¹ * m/400 ≤ averageDeparture q k T := by
  obtain ⟨c,-,hX⟩ := swap_regular hd
  obtain ⟨X,-,-,hS,hct⟩ := hX q hH h0 htr
  rw [averageDeparture_eq X hct]
  exact LaxChain.clock_of_first X hT hm hh (hS ▸ hfloor)

end Kpz.Transport
