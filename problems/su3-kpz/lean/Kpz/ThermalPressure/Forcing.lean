import Kpz.ThermalPressure.Flux

/-!
# Centering eliminates all linear forcing on the pressure remainder
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


variable {F G X Y : Family d} {Z : ℝ → Family d} {t : ℝ} {B D : ThermalState.Fusion.Field d}

lemma residual_growth (hf : Hol F) (hg : Hol G) (he : AtAxis fun i u => defect F i u = G i u)
    (hb : Growth 0 6 G) : Growth 0 5 (defect F) :=
  (hb.congr (hg.identity hf.defect (he.mono fun _ _ hx => hx.symm))).relax
    (by decide) (by decide)

lemma second_size (h : Far X) (g : Far Y) (hg : Far G) :
    Growth 0 6 (rate X * (ver G-hor G) +
      mixedWeight X * (1-mixedWeight X) * Y^2) :=
  (h.rate_linear (hg.ver.sub hg.hor)).add (h.rate_square g)

lemma second_hol (h : Far X) (g : Far Y) (hg : Far G) :
    Hol (rate X * (ver G-hor G) +
      mixedWeight X * (1-mixedWeight X) * Y^2) := by
  have hm : Hol (mixedWeight X) := (weight_hol d).add h.rate_hol
  rw [sq]
  exact (h.rate_hol.mul (hg.ver.hol.sub hg.hor.hol)).add
    ((hm.mul ((unit_hol d).sub hm)).mul (g.hol.mul g.hol))

theorem forcing (h : Regular Z) (he : ∀ r, Equation (Z r) (line B D r))
    {U : Fin 3 → Family d}
    (ha : ∀ j, Agrees (U j) (jets Z t j)) (hu : ∀ j, Far (U j)) (hx : Far X) (hy : Far Y)
    (hs : AtAxis fun i u => X i u = (tilt (logarithm (Z t)) (line B D t) i u:ℂ))
    (hr : AtAxis fun i u => Y i u =
      (tilt (ThermalState.Fusion.realPart (first Z t)) D i u:ℂ))
    (j : Fin 3) : Growth 0 5 (defect (U j)) := by
  have hf := hu j
  have hz := (ha j).defect_axis hf.hol (real_jet h t j)
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
  · refine residual_growth hf.hol hx.corr_hol ?_ hx.corr_size
    refine (hz.and hs).mono fun i u hm => ?_
    have hb := hm.1
    change defect (U 0) i u = (currentError (jets Z t 0) i u:ℂ) at hb
    rw [hb,value_error h he,real_correction hm.2]
  · refine residual_growth hf.hol (hx.rate_hol.mul hy.hol) ?_ (hx.rate_linear hy)
    refine ((hz.and hs).and hr).mono fun i u hm => ?_
    have hb : defect (U 1) i u = (currentError (first Z t) i u:ℂ) := hm.1.1
    rw [hb,first_error h he,Pi.mul_apply,Pi.mul_apply,real_rate hm.1.2,hm.2,
      Complex.ofReal_mul]
    rfl
  · refine residual_growth hf.hol (second_hol hx hy hf) ?_ (second_size hx hy hf)
    have hm := (ha 2).neighbours (real_jet h t 2)
    refine (((hz.and hs).and hr).and hm).mono fun i u hl => ?_
    have hb : defect (U 2) i u = (currentError (second Z t) i u:ℂ) := hl.1.1.1
    have ht : hor (U 2) i u =
        (horizontal (ThermalState.Fusion.realPart (second Z t)) i u:ℂ) := hl.2.1
    have hv : ver (U 2) i u =
        (vertical (ThermalState.Fusion.realPart (second Z t)) i u:ℂ) := hl.2.2
    simp only [hb,second_error h he,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,
      Pi.one_apply,real_rate hl.1.1.2,real_weight hl.1.1.2,hl.1.2,ht,hv,probability]
    push_cast
    rfl

end Kpz.ThermalPressure
