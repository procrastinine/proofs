module

public import Kpz.Profile.WavePainleveEvolutionMixed
public import Kpz.Profile.WavePainleveEvolutionSmooth

/-!
# Joint smoothness in physical coordinates

The physical change of variables and the logarithm are smooth
at every strictly positive time. The same statements hold after
restriction to either of the two coordinate planes.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace Kpz.Profile.Painleve.Evolution

section Composition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {t x r : E → ℝ} {z : E}
  (ht : 0 < t z) (h₀ : ContDiffAt ℝ ∞ t z)
  (h₁ : ContDiffAt ℝ ∞ x z) (h₂ : ContDiffAt ℝ ∞ r z)

include ht h₀

private lemma smooth_a : ContDiffAt ℝ ∞ (fun w => a (t w)) z :=
  h₀.rpow contDiffAt_const ht.ne'

include h₁ h₂

private lemma smooth_coordinates : ContDiffAt ℝ ∞
    (fun w => (y (t w) (x w),s (t w) (x w) (r w))) z := by
  have ha := smooth_a ht h₀
  have hb := a_pos ht
  have hy : ContDiffAt ℝ ∞ (fun w => y (t w) (x w)) z :=
    h₁.div (contDiffAt_const.mul (ha.pow 2)) (by change (2:ℝ)*a (t z)^2 ≠ 0; positivity)
  exact hy.prodMk ((h₂.div ha hb.ne').add (hy.pow 2))

theorem smooth_g (T : Tilt) :
    ContDiffAt ℝ ∞ (fun w => g T (t w) (x w) (r w)) z :=
  (smooth_a ht h₀).mul
    ((primitive_smooth T).contDiffAt.comp z (smooth_coordinates ht h₀ h₁ h₂))

theorem smooth_U (T : Tilt) :
    ContDiffAt ℝ ∞ (fun w => U T (t w) (x w) (r w)) z :=
  (pair_smooth T).1.contDiffAt.comp z (smooth_coordinates ht h₀ h₁ h₂)

theorem smooth_rho (T : Tilt) :
    ContDiffAt ℝ ∞ (fun w => rho T (t w) (x w) (r w)) z :=
  ((density_smooth T).contDiffAt.comp z (smooth_coordinates ht h₀ h₁ h₂)).div
    (smooth_a ht h₀) (a_pos ht).ne'

theorem smooth_logTau {T : Tilt} {H F : ℝ → ℝ} {A B : ℝ}
    (hw : Weight T.q 1 H F) (h : Admissible A B) :
    ContDiffAt ℝ ∞ (fun w => logTau T F A B (t w) (x w) (r w)) z := by
  have hs := (smooth_coordinates ht h₀ h₁ h₂).snd
  have hF := (weight_smooth T hw).2.contDiffAt.comp z hs
  exact (hF.mul (contDiffAt_const.add
    (contDiffAt_const.mul (smooth_g ht h₀ h₁ h₂ T)))).log (tau_pos hw ht _ _ h).ne'

end Composition

variable {T : Tilt} {H F : ℝ → ℝ} {A B t : ℝ}
  (hw : Weight T.q 1 H F) (h : Admissible A B) (ht : 0 < t) (x r : ℝ)

include ht

theorem regular_g_position (T : Tilt) : RegularAt (g T t) x r :=
  smooth_g (t:=fun _ => t) ht contDiffAt_const contDiffAt_fst contDiffAt_snd T

theorem regular_g_time (T : Tilt) : RegularAt (fun u => g T u x) t r :=
  smooth_g (t:=Prod.fst) ht contDiffAt_fst contDiffAt_const contDiffAt_snd T

include hw h

theorem regular_log_position : RegularAt (logTau T F A B t) x r :=
  smooth_logTau (t:=fun _ => t) ht contDiffAt_const contDiffAt_fst contDiffAt_snd hw h

theorem regular_log_time : RegularAt (fun u => logTau T F A B u x) t r :=
  smooth_logTau (t:=Prod.fst) ht contDiffAt_fst contDiffAt_const contDiffAt_snd hw h

end Kpz.Profile.Painleve.Evolution
