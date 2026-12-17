import Kpz.ThermalPressure.GreenCharge

/-!
# Temperature and rapidity derivatives satisfy the same shifted equation
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


variable {F X Y : Family d}

lemma mixed_deriv {x : ℂ} (h : HasDerivAt (F i) x z)
    (hc : 1 + increment F i z ∈ Complex.slitPlane) :
    HasDerivAt (logp (increment F) i) (mixedWeight F i z * x) z := by
  have hg := (((h.cexp.sub_const 1).const_mul (priorWeight i z)).const_add 1)
  have he := hg.clog hc
  refine he.congr_deriv ?_
  have hn := Complex.slitPlane_ne_zero hc
  change 1 + priorWeight i z * (Complex.exp (F i z)-1) ≠ 0 at hn
  simp only [mixedWeight,rate,Pi.add_apply,Pi.mul_apply,Pi.inv_apply,Pi.sub_apply,
    Pi.one_apply,increment,expm]
  field_simp
  ring

lemma GreenRelation.rapid (h : GreenRelation F (logp (increment F))) (hf : Far F) :
    GreenRelation (species F 1) (mixedWeight F * species F 1) := by
  have hd : Remote fun i z => HasDerivAt (F i) (species F 1 i z) z :=
    Remote.mono hf.hol fun _ _ he => by simpa [species] using he.differentiableAt.hasDerivAt
  refine h.derive hd ?_
  refine (hd.and (hf.inc_size.small (by decide) (by norm_num : (0:ℝ) < 1/2))).mono ?_
  exact fun _ _ he => mixed_deriv he.1
    (Complex.mem_slitPlane_of_norm_lt_one (he.2.trans_lt (by norm_num)))

variable {Z : ℝ → Family d} {t : ℝ} {B D : ThermalState.Fusion.Field d}
    {M N : Family d} (h : Regular Z) (he : ∀ s, Equation (Z s) (line B D s))
    (hx : AtAxis fun i u => X i u = (tilt (logarithm (Z t)) (line B D t) i u : ℂ))
include h he hx

lemma green_value (hm : GreenRelation M (priorWeight * M)) (ha : Agrees F (jets Z t 0))
    (hf : Hol F) (hy : Far X) (hX : X = charge F M) :
    GreenRelation X (logp (increment X)) := by
  subst X
  apply hm.logarithm
  apply hf.defect.identity hy.corr_hol
  refine ((ha.defect_axis hf (real_jet h _ _)).and hx).mono fun i u hg => ?_
  rw [hg.1,value_error h he,real_correction hg.2]

lemma green_tangent (hn : GreenRelation N (priorWeight * N))
    (ha : Agrees F (jets Z t 1)) (hf : Hol F) (hy : Far X) (hy' : Far Y)
    (hr : AtAxis fun i u => Y i u = (tilt (realPart (first Z t)) D i u : ℂ))
    (hY : Y = charge F N) :
    GreenRelation Y (mixedWeight X * Y) := by
  subst Y
  apply hn.tangent
  apply hf.defect.identity (hy.rate_hol.mul hy'.hol)
  refine (((ha.defect_axis hf (real_jet h _ _)).and hx).and hr).mono fun i u hg => ?_
  have hb : defect F i u = (currentError (first Z t) i u:ℂ) := hg.1.1
  rw [hb,first_error h he,Pi.mul_apply,Pi.mul_apply,real_rate hg.1.2,hg.2,
    Complex.ofReal_mul]
  rfl


end Kpz.ThermalPressure
