import Kpz.ThermalPressure.Width

/-!
# From an approximate solution of the fusion equation to its width asymptotics
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


variable {F G : Family d} {J : ℂ} {p q : ℕ}

lemma Hol.layers (hf : ∀ a : Jet.Plane d,
    Large fun n z => AnalyticAt ℂ (F (a,n)) z) : Hol F := by
  have he (a : Jet.Plane d) :
      Remote fun (i : RowIndex d) z => AnalyticAt ℂ (F (a,i.2)) z := by
    obtain ⟨L,hL⟩ := (hf a).on_cone
    exact (Remote.cone_far d L).mono fun i z h => hL _ _ h.1 h.2
  exact (Remote.finite_all (R := fun a (i : RowIndex d) z =>
    AnalyticAt ℂ (F (a,i.2)) z) he).mono fun i _ h => h i.1

lemma leading_hol (d : ℕ) : Hol (leading (d:=d)) := by
  refine (Remote.cone_far d 0).mono ?_
  intro i z h
  have hn : quadratic i z ≠ 0 := by
    intro he
    have hv := cone_denom i h.1
    rw [he,norm_zero] at hv
    nlinarith [scale_one i z]
  have ha : AnalyticAt ℂ (quadratic i) z :=
    (analyticAt_id.pow 2).add (analyticAt_const (v := ((width i:ℂ) + (height i.1:ℂ))^2 / 4))
  exact (analyticAt_const (v:=(variance i:ℂ))).div (ha.pow 2) (pow_ne_zero 2 hn)

lemma harmonic_hol (d : ℕ) : Hol (harmonic (d:=d)) := by
  have h : Hol (harmonic (d:=d) - leading) := by
    apply Hol.layers
    intro a
    refine (factor_order a).analytic.mono ?_
    intro n z hz
    show AnalyticAt ℂ (principalDiff a n) z
    rw [show principalDiff a n = fun z => (size d n:ℂ) * principalFactor a n z from
      funext fun z => factor_identity a n z]
    exact analyticAt_const.mul hz
  simpa using h.add (leading_hol d)

lemma Growth.from_step (h : ∀ a : Jet.Plane d, TailBound q (fun n => F (a,n))) :
    Growth 1 q (forward F) := by
  obtain ⟨C,L,hC,he⟩ := TailBound.uniform (f:=fun a n => F (a,n)) h
  refine ⟨C,hC,(Remote.cone_far d L).mono fun i z ht => ?_⟩
  rw [pow_one]
  exact (he i.1 i.2 z ht.1 ht.2).2

lemma forwards_sub (F G : Family d) : forward (F-G) = forward F - forward G := by
  funext i z
  exact sub_sub_sub_comm ..

lemma forwards_smul (J : ℂ) (F : Family d) : forward (J • F) = J • forward F := by
  funext i z
  exact (smul_sub J (F (i.1,i.2+1) z) (F i z)).symm

lemma defect_sub (F G : Family d) : defect (F-G) = defect F - defect G := by
  funext i z
  simp only [defect,rim,hor,ver,Pi.sub_apply,Finset.sum_sub_distrib]
  ring

lemma defect_smul (J : ℂ) (F : Family d) : defect (J • F) = J • defect F := by
  funext i z
  simp only [defect,rim,hor,ver,Pi.smul_apply,smul_eq_mul,←Finset.mul_sum]
  ring

lemma gradient_leading (h : Hol F) (he : Growth 2 5 (F-J • leading))
    (hd : Growth 0 5 (defect F)) :
    Growth 1 5 (forward (F-J • leading)) := by
  have hh : Growth 2 5 (F-J • harmonic) := by
    simpa [smul_sub] using he.sub ((principal_growth d).smul J)
  have hx : Growth 0 5 (defect (F-J • harmonic)) := by
    rw [defect_sub,defect_smul,show defect (harmonic (d:=d)) = 0 from
      funext fun i => funext fun z => harmonic_exact i z,smul_zero,sub_zero]
    exact hd
  have hp : Growth 1 5 (forward (harmonic (d:=d)-leading)) :=
    Growth.from_step principal_tail
  have hg := (gradient_bound (h.sub ((harmonic_hol d).smul J)) hh hx).add (hp.smul J)
  simp only [forwards_sub,forwards_smul,smul_sub] at hg ⊢
  exact hg.congr (Remote.all fun _ _ => by simp only [Pi.add_apply,Pi.sub_apply];abel)

end Kpz.ThermalPressure
