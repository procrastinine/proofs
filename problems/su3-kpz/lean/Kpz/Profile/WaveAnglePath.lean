import Kpz.Profile.WaveEnergyRows

/-!
# Differentiating the symmetric pair of lifts

An imaginary shift of size t/2 produces a real change of argument.
Its sine defect has derivative equal to the rate of change of that
argument times a nonnegative weight. The expectation of the weight is
controlled by the chord estimate for the paired gates.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}


namespace JointRows
namespace Continuation

variable {J : JointRows hS q Q κ} (A : J.Continuation)


attribute [local irreducible] pathDerivative

def penalty (p : ℝ × Ω) (i : RowIndex d) (u t : ℝ) :=
  1 - Real.cos (A.H p i u t)

def speed (p : ℝ × Ω) (i : RowIndex d) (u t : ℝ) :=
  (pathDerivative (A.θ p i) (upperPoint u t) * (Complex.I/2) +
    pathDerivative (A.θ p i) (conj (upperPoint u t)) * (-(Complex.I/2))).re

def variation (p : ℝ × Ω) (i : RowIndex d) (u t : ℝ) :=
  A.penalty p i u t * A.speed p i u t

lemma penalty_nonneg (p : ℝ × Ω) (i : RowIndex d) (u t : ℝ) :
    0 ≤ A.penalty p i u t := sub_nonneg.mpr (cos_le_one _)

lemma penalty_le (p : ℝ × Ω) (i : RowIndex d) (u t : ℝ) :
    A.penalty p i u t ≤ 2 := by unfold penalty; linarith [neg_one_le_cos (A.H p i u t)]

lemma penalty_chord (p : ℝ × Ω) (i : RowIndex d) (u : ℝ) {t : ℝ} (ht : |t| < 1) :
    2 * A.penalty p i u t = ‖A.pairPhase p i u t - A.pairPhase p i u 0‖^2 := by
  rw [A.chord_norm _ _ _ (by simp : |(0:ℝ)| < 1) ht,A.H_zero,Angle.unit_zero,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_one,
    Complex.normSq_eq_norm_sq,Angle.norm_unit,map_one,mul_one,Angle.unit,
    Complex.exp_ofReal_mul_I_re,penalty]
  ring

attribute [local irreducible] stripPhase

set_option maxHeartbeats 500000 in
lemma derivative_H (p : ℝ × Ω) (i : RowIndex d) (u : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasDerivAt (A.H p i u) (A.speed p i u t) t := by
  let upper := fun z : ℂ => (u:ℂ) + Complex.I * (z/2)
  let lower := fun z : ℂ => (u:ℂ) - Complex.I * (z/2)
  have hl (s : ℝ) : conj (upperPoint u s) = lower s := by
    simp [upperPoint,lower,map_div₀,sub_eq_add_neg,
      show conj (2:ℂ) = 2 by rw [← one_add_one_eq_two,map_add,map_one]]
  have hp : HasDerivAt upper (Complex.I/2) (t:ℂ) := by
    have h := ((((hasDerivAt_id' (t:ℂ)).div_const 2).const_mul Complex.I).const_add (u:ℂ))
    simpa only [mul_one_div,upper] using h
  have hn : HasDerivAt lower (-(Complex.I/2)) (t:ℂ) := by
    have h := ((((hasDerivAt_id' (t:ℂ)).div_const 2).const_mul Complex.I).const_sub (u:ℂ))
    simpa only [mul_one_div,lower] using h
  have hd : AnalyticOnNhd ℂ (A.θ p i) strip := (A.phase i p).lift
  have hu := (hd _ (upper_mem_strip ht u)).differentiableAt
  have hv := (hd _ (lower_mem_strip ht u)).differentiableAt
  rw [speed,pathDerivative_eq hu,pathDerivative_eq hv,hl]
  rw [hl] at hv
  have hs := ((hu.hasDerivAt.comp (t:ℂ) hp).add
    (hv.hasDerivAt.comp (t:ℂ) hn)).sub_const (2 * A.θ p i (u:ℂ))
  have he : A.H p i u = fun s : ℝ =>
      (A.θ p i (upper s) + A.θ p i (lower s) - 2 * A.θ p i (u:ℂ)).re := by
    funext s
    rw [H,hl]
    rfl
  rw [he]
  exact hs.real_of_complex

lemma derivative_defect (p : ℝ × Ω) (i : RowIndex d) (u : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasDerivAt (fun t => Angle.defect (A.H p i u t)) (A.variation p i u t) t := by
  have h := A.derivative_H p i u ht
  rw [variation,penalty,sub_mul,one_mul]
  exact h.sub h.sin

lemma speed_bound (p : ℝ × Ω) (i : RowIndex d) (u : ℝ) {t : ℝ} (ht : |t| < 1) :
    |A.speed p i u t| ≤
      (‖deriv (A.θ p i) (upperPoint u t)‖ + ‖deriv (A.θ p i) (conj (upperPoint u t))‖)/2 := by
  have hd : AnalyticOnNhd ℂ (A.θ p i) strip := (A.phase i p).lift
  rw [speed,pathDerivative_eq (hd _ (upper_mem_strip ht u)).differentiableAt,
    pathDerivative_eq (hd _ (lower_mem_strip ht u)).differentiableAt]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans_eq ?_)
  rw [norm_mul,norm_mul,norm_neg,norm_div,Complex.norm_I,show ‖(2:ℂ)‖ = 2 by norm_num]
  ring

lemma measurable_variation (k : ℝ) (i : RowIndex d) (u : ℝ) :
    Measurable (fun p : Ω × ℝ => A.variation (k,p.1) i u p.2) := by
  let f := fun w : Ω => A.θ (k,w) i
  have hm : Measurable (Function.uncurry f) := Angle.lift_measurable (A.measurable_fibre k i)
  have hd := Angle.measurable_path hm
  have he : Measurable (fun p : Ω × ℝ => (p.1,upperPoint u p.2)) :=
    measurable_fst.prodMk ((show Continuous (upperPoint u) by unfold upperPoint; fun_prop).measurable.comp
      measurable_snd)
  have he' : Measurable (fun p : Ω × ℝ => (p.1,conj (upperPoint u p.2))) :=
    measurable_fst.prodMk (Complex.continuous_conj.measurable.comp (measurable_snd.comp he))
  have hθ : Measurable (fun p : Ω × ℝ => A.θ (k,p.1) i u) :=
    hm.comp (measurable_fst.prodMk (measurable_const (a := (u:ℂ))))
  have hh : Measurable (fun p : Ω × ℝ => A.H (k,p.1) i u p.2) :=
    (((hm.comp he).add (hm.comp he')).sub (measurable_const.mul hθ)).re
  have hs : Measurable (fun p : Ω × ℝ => A.speed (k,p.1) i u p.2) :=
    (((hd.comp he).mul measurable_const).add ((hd.comp he').mul measurable_const)).re
  exact (measurable_const.sub hh.cos).mul hs

lemma continuous_variation (p : ℝ × Ω) (i : RowIndex d) (u : ℝ) {T : ℝ} (hT : T < 1) :
    ContinuousOn (A.variation p i u) (Icc 0 T) := by
  have hd : AnalyticOnNhd ℂ (A.θ p i) strip := (A.phase i p).lift
  have hq : ContinuousOn (pathDerivative (A.θ p i)) strip :=
    hd.deriv.continuousOn.congr (fun z hz => pathDerivative_eq (hd _ hz).differentiableAt)
  have he : Continuous (upperPoint u) := by unfold upperPoint; fun_prop
  have hs (t : ℝ) (ht : t ∈ Icc 0 T) : |t| < 1 :=
    (abs_of_nonneg ht.1).trans_lt (ht.2.trans_lt hT)
  have h₁ := hq.comp (he.continuousOn (s := Icc 0 T))
    (fun t ht => upper_mem_strip (hs t ht) u)
  have h₂ := hq.comp ((continuous_star.comp he).continuousOn (s := Icc 0 T))
    (fun t ht => lower_mem_strip (hs t ht) u)
  have h₃ : ContinuousOn (A.speed p i u) (Icc 0 T) :=
    Complex.continuous_re.comp_continuousOn
      ((h₁.mul continuousOn_const).add (h₂.mul continuousOn_const))
  exact (continuousOn_const.sub (Real.continuous_cos.comp_continuousOn
    (A.continuous_H p i u hT))).mul h₃

theorem lift_integral (p : ℝ × Ω) (i : RowIndex d) (u : ℝ) {T : ℝ} (hT₀ : 0 ≤ T)
    (hT : T < 1) :
    (∫ t in Ioc 0 T, A.variation p i u t) = Angle.defect (A.H p i u T) := by
  have hi : IntervalIntegrable (A.variation p i u) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT₀]
    exact A.continuous_variation p i u hT
  have hd (t) (ht : t ∈ uIcc 0 T) :
      HasDerivAt (fun x => Angle.defect (A.H p i u x)) (A.variation p i u t) t := by
    rw [uIcc_of_le hT₀] at ht
    exact A.derivative_defect p i u ((abs_of_nonneg ht.1).trans_lt (ht.2.trans_lt hT))
  rw [← intervalIntegral.integral_of_le hT₀,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,A.H_zero,Angle.defect_zero,sub_zero]

end Continuation
end JointRows
end Kpz.Profile.Cut
