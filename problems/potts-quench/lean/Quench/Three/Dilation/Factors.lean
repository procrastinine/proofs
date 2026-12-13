module

public import Quench.Three.Dilation.Periodic

/-!
# Selecting the permitted exponents of a translation equation
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Magnetic.Dilation

open scoped Real


open Complex
variable {f : ℂ → ℂ} {a b : ℝ}

structure Controlled (f : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ f
  growth : Growth f

def phase (b : ℝ) := exp (-(b:ℂ)*π/2*I)

theorem phase_norm (b : ℝ) : ‖phase b‖ = 1 := by
  simp [phase,norm_exp]

theorem Controlled.next (h : Controlled f) (b : ℝ) : Controlled (shift b f) := by
  refine ⟨fun z => ((h.diff _).comp z
    (f := fun w : ℂ => w - π/2*I) (by fun_prop)).sub
    ((h.diff z).const_mul _),?_⟩
  intro D hD
  obtain ⟨C,hC,hc⟩ := h.growth (D+π/2) (by positivity)
  refine ⟨2*C,by positivity,?_⟩
  intro z hz
  have hz' : |(z-π/2*I).im| ≤ D + π/2 := by
    simp only [sub_im,mul_I_im,div_ofNat_re,ofReal_re]
    exact (abs_sub _ _).trans (add_le_add hz (abs_of_pos (by positivity)).le)
  have hl := hc _ hz'
  simp only [sub_re,mul_I_re,div_ofNat_im,ofReal_im,zero_div,neg_zero,sub_zero] at hl
  refine (norm_sub_le _ _).trans ?_
  change ‖f (z - π/2*I)‖ + ‖phase b * f z‖ ≤ _
  rw [norm_mul,phase_norm,one_mul]
  linarith [hc z (hz.trans (le_add_of_nonneg_right (by positivity)))]

theorem Controlled.iterate (h : Controlled f) (l : List ℝ) : Controlled (shifts l f) := by
  induction l with
  | nil => exact h
  | cons b l ih => exact ih.next b

theorem Controlled.eigen (h : Controlled f) (hb : |b| ≤ 2) (he : shift b f = 0) (z : ℂ) :
    f z = f 0 * exp (b*z) := by
  let g (w : ℂ) := f w / exp ((b:ℂ)*w)
  have hd : Differentiable ℂ g :=
    h.diff.div (by fun_prop) (fun _ => exp_ne_zero _)
  have hp : Function.Periodic g (π/2*I) := by
    intro w
    have hw := congrFun he (w + π/2*I)
    simp only [shift,Pi.zero_apply,add_sub_cancel_right,sub_eq_zero] at hw
    change g (w + π/2*I) = g w
    unfold g
    rw [hw]
    rw [div_eq_div_iff (exp_ne_zero _) (exp_ne_zero _),mul_assoc,mul_left_comm (exp _),← Complex.exp_add]
    congr 2
    ring
  have hg : ∃ M : ℝ, ∀ w : ℂ, |w.im| ≤ π → ‖g w‖ ≤ M * Real.exp (3*|w.re|) := by
    obtain ⟨C,hC,hc⟩ := h.growth π Real.pi_pos
    refine ⟨2*C,fun w hw => ?_⟩
    rw [show g w = _ from rfl,norm_div,norm_exp,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,
      div_le_iff₀ (Real.exp_pos _),mul_assoc,← Real.exp_add]
    have hl : -(2 * |w.re|) ≤ b * w.re := by
      have hh := mul_le_mul_of_nonneg_right hb (abs_nonneg w.re)
      rw [← abs_mul] at hh
      linarith [(neg_le_abs _).trans hh]
    refine (hc w hw).trans ?_
    have h₁ : Real.exp (-(3/4)*w.re) ≤ Real.exp (3*|w.re| + b*w.re) :=
      Real.exp_le_exp.mpr (by linarith [neg_le_abs w.re,abs_nonneg w.re])
    have h₂ : Real.exp (9/10*w.re) ≤ Real.exp (3*|w.re| + b*w.re) :=
      Real.exp_le_exp.mpr (by linarith [le_abs_self w.re,abs_nonneg w.re])
    rw [mul_assoc,two_mul,← mul_add]
    exact mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hC.le
  have hz := periodic_constant hd hp hg z
  simpa only [g,mul_zero,Complex.exp_zero,div_one,div_eq_iff (exp_ne_zero _)] using hz


theorem Controlled.exclude (h : Controlled f) (hb : |b| ≤ 2)
    (hx : ¬ (-(3/4) ≤ b ∧ b ≤ 9/10)) (he : shift b f = 0) : f = 0 := by
  obtain ⟨C,hC,hc⟩ := h.growth 1 one_pos
  let p : ℝ := -(3/4) - b
  let q : ℝ := 9/10 - b
  have hu (t : ℝ) : ‖f 0‖ ≤ C * (Real.exp (p*t) + Real.exp (q*t)) := by
    have ht := hc t (by simp)
    rw [h.eigen hb he t,norm_mul,norm_exp,← ofReal_mul,ofReal_re,ofReal_re] at ht
    apply le_of_mul_le_mul_right _ (Real.exp_pos (b*t))
    rw [mul_assoc C,add_mul,← Real.exp_add,← Real.exp_add,
      show p*t+b*t= -(3/4)*t by unfold p; ring,show q*t+b*t=9/10*t by unfold q; ring]
    exact ht
  have h₀ : ‖f 0‖ ≤ 0 := by
    by_cases hl : b < -(3/4)
    · have hp : 0 < p := sub_pos.mpr hl
      have hq : 0 < q := sub_pos.mpr (by linarith)
      have ht := ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hp)).add
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hq))).const_mul C
      rw [add_zero,mul_zero] at ht
      exact le_of_tendsto_of_tendsto' tendsto_const_nhds ht hu
    have hr : 9/10 < b := lt_of_not_ge (fun h' => hx ⟨le_of_not_gt hl,h'⟩)
    have hp : p < 0 := sub_neg.mpr (by linarith)
    have hq : q < 0 := sub_neg.mpr hr
    have ht := ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hp)).add
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hq))).const_mul C
    rw [add_zero,mul_zero] at ht
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds ht hu
  funext z
  rw [h.eigen hb he z,norm_le_zero_iff.mp h₀,zero_mul,Pi.zero_apply]

theorem shift_shifts (b : ℝ) (l : List ℝ) (f : ℂ → ℂ) :
    shift b (shifts l f) = shifts l (shift b f) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [shifts_cons,shift_comm,ih,shifts_cons]

theorem Controlled.filter (h : Controlled f) (l : List ℝ) (hb : ∀ b ∈ l, |b| ≤ 2)
    (he : shifts l f = 0) : shifts (l.filter fun b => -(3/4) ≤ b ∧ b ≤ 9/10) f = 0 := by
  induction l generalizing f with
  | nil => exact he
  | cons a l ih =>
    have hl : ∀ b ∈ l, |b| ≤ 2 := fun b h' => hb b (List.mem_cons_of_mem _ h')
    rw [shifts_cons] at he
    rw [List.filter_cons]
    by_cases ha : -(3/4) ≤ a ∧ a ≤ 9/10
    · rw [ite_eq_left (decide_eq_true ha),shifts_cons]
      rw [shift_shifts] at he ⊢
      exact ih (h.next a) hl he
    · simp only [ha,decide_false,Bool.false_eq_true,ite_false]
      exact ih h hl ((h.iterate l).exclude (hb a (by simp)) ha he)

theorem phase_log (ha : |a| < 2) : log (phase a) = -(a:ℂ)*π/2*I := by
  rw [phase]
  apply Complex.log_exp
  all_goals
    simp only [mul_I_im,div_ofNat_re,mul_re,neg_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    linarith [mul_lt_mul_of_pos_right (abs_lt.mp ha).1 Real.pi_pos,
      mul_lt_mul_of_pos_right (abs_lt.mp ha).2 Real.pi_pos]

theorem phase_ne (ha : |a| < 2) (hb : |b| < 2) (hne : a ≠ b) : phase a ≠ phase b := by
  intro h
  have he := congrArg log h
  rw [phase_log ha,phase_log hb] at he
  have ht := mul_right_cancel₀ Complex.I_ne_zero he
  have hp : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have := mul_right_cancel₀ hp ((div_left_inj₀ (two_ne_zero (α := ℂ))).mp ht)
  exact hne (ofReal_injective (neg_injective this))

theorem reconstruct (h : phase a ≠ phase b) (f : ℂ → ℂ) (z : ℂ) :
    f z = (shift b f z - shift a f z) / (phase a - phase b) := by
  rw [eq_div_iff (sub_ne_zero.mpr h)]
  unfold shift phase
  ring

theorem Controlled.two (h : Controlled f) (ha : |a| < 2) (hb : |b| < 2)
    (hne : a ≠ b) (he : shift a (shift b f) = 0) :
    ∃ A B : ℂ, ∀ z : ℂ, f z = A * exp (a*z) + B * exp (b*z) := by
  refine ⟨shift b f 0 / (phase a - phase b),-shift a f 0 / (phase a - phase b),fun z => ?_⟩
  have h' := shift_comm b a f |>.trans he
  refine (reconstruct (phase_ne ha hb hne) f z).trans ?_
  rw [(h.next b).eigen ha.le he z,(h.next a).eigen hb.le h' z]
  ring
end Quench.Potts.Three.Magnetic.Dilation
end
