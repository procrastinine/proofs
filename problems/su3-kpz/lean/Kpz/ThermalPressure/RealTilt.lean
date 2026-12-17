import Kpz.ThermalPressure.Axis

/-!
# Real identities for the logarithm and the tilted probability
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


variable {F G : Family d} {Z : ℝ → Family d} {t : ℝ} {x : ℝ}

lemma axis_log (h : Regular Z) (t : ℝ) (i : RowIndex d) (u : ℝ) :
    jets Z t 0 i u = (logarithm (Z t) i u : ℂ) := by
  have he : Z t i u = ((Z t i u).re:ℂ) :=
    Complex.ext rfl ((h.positive t i u).2.trans (Complex.ofReal_im _).symm)
  rw [logarithm,Complex.ofReal_log (h.positive t i u).1.le,←he]
  rfl

lemma real_log (h : Regular Z) (t : ℝ) : ThermalState.Fusion.realPart (jets Z t 0) = logarithm (Z t) := by
  funext i u
  rw [ThermalState.Fusion.realPart,axis_log h,Complex.ofReal_re]

lemma real_jet (h : Regular Z) (t : ℝ) (j : Fin 3) : RealAxis (jets Z t j) := by
  have hf (t : ℝ) (i : RowIndex d) (u : ℝ) : (first Z t i u).im = 0 := by
    rw [h.first_real t i u,Complex.ofReal_im]
  intro i u
  fin_cases j
  · change (jets Z t 0 i u).im = 0
    rw [axis_log h,Complex.ofReal_im]
  · exact hf t i u
  · exact zero_imag_deriv (h.first.derivative t i (inside_real u)) fun s => hf s i u

lemma real_increment (hx : F i z = (x:ℂ)) :
    1+increment F i z = (mix (base i) x:ℂ) := by
  rw [increment,Pi.mul_apply,Pi.mul_apply,priorWeight,expm,hx,mix]
  push_cast
  ring

lemma real_correction (hx : F i z = (x:ℂ)) :
    correction F i z = ((Real.log (mix (base i) x)-base i*x:ℝ):ℂ) := by
  rw [correction,Pi.sub_apply,Pi.sub_apply,logp,real_increment hx,←Complex.ofReal_log
    (mix_pos (base_mem i) x).le,Pi.mul_apply,Pi.mul_apply,priorWeight,hx]
  push_cast
  rfl

lemma real_rate (hx : F i z = (x:ℂ)) :
    rate F i z = ((tilted (base i) x - base i:ℝ):ℂ) := by
  rw [rate,Pi.mul_apply,Pi.mul_apply,Pi.mul_apply,Pi.mul_apply,Pi.inv_apply,Pi.inv_apply,
    Pi.add_apply,Pi.add_apply,Pi.one_apply,Pi.one_apply,real_increment hx,Pi.sub_apply,
    Pi.sub_apply,Pi.one_apply,Pi.one_apply,priorWeight,increment,Pi.mul_apply,Pi.mul_apply,
    priorWeight,expm,hx]
  have ht : tilted (base i) x = base i * Real.exp x / mix (base i) x := rfl
  rw [ht,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_exp]
  have hn := Complex.ofReal_ne_zero.mpr (mix_pos (base_mem i) x).ne'
  field_simp
  rw [mix]
  push_cast
  ring

lemma real_weight (hx : F i z = (x:ℂ)) :
    mixedWeight F i z = (tilted (base i) x:ℂ) := by
  rw [mixedWeight,Pi.add_apply,Pi.add_apply,priorWeight,real_rate hx,Complex.ofReal_sub]
  ring

def charge (F G : Family d) := ver F - hor F + G

lemma Far.charge (hf : Far F) (hg : Far G) : Far (charge F G) :=
  (hf.ver.sub hf.hor).add hg

lemma Agrees.charge_axis {X : Family d} {B : Field d} (h : Agrees F G) (hr : RealAxis G)
    (hx : ∀ i (u : ℝ), X i u = (B i u:ℂ)) :
    AtAxis fun i u => charge F X i u = (tilt (ThermalState.Fusion.realPart G) B i u:ℂ) := by
  refine (h.neighbours hr).mono fun i u he => ?_
  rw [charge,Pi.add_apply,Pi.add_apply,Pi.sub_apply,Pi.sub_apply,he.1,he.2,hx,
    tilt,Complex.ofReal_add,Complex.ofReal_sub]

end Kpz.ThermalPressure
