module

public import Kpz.Profile.WavePainleveEvolutionTilt

/-!
# Derivatives in the edge coordinate and along curves

Two derivatives of the density suffice for both the third derivative
of the distribution function and the fourth derivative of its
primitive. We compute them before changing the length scale.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace Kpz.Profile.Painleve.Evolution

variable (T : Tilt) (y s : ℝ)

def p₁ (y s : ℝ) := T.v s*C T y s + y*R T y s + 4*T.q s^2*T.P |y| s

def p₂ (y s : ℝ) := (s+6*T.q s^2+y^2)*T.p |y| s +
  2*y*T.v s*D T y s + 12*T.q s*T.v s*T.P |y| s

lemma edge_G : HasDerivAt (T.G |y|) (T.P |y| s) s :=
  (T.cumulative (abs_nonneg y)).first s

lemma edge_P : HasDerivAt (T.P |y|) (T.p |y| s) s :=
  (T.pair (abs_nonneg y)).product s

lemma edge_C : HasDerivAt (C T y) (y*D T y s+4*T.q s*T.P |y| s) s := by
  have h := T.norm_pair_deriv (abs_nonneg y) s
  rw [scaled_difference] at h
  exact h

lemma edge_p : HasDerivAt (T.p |y|) (p₁ T y s) s := by
  refine ((T.scalar.first s).mul (edge_C T y s)).congr_deriv ?_
  unfold p₁ R
  ring

lemma edge_p₁ : HasDerivAt (p₁ T y) (p₂ T y s) s := by
  have hu := (T.scalar.second s).mul (edge_C T y s)
  have hv := (edge_R T y s).const_mul y
  have hw := (((T.scalar.first s).pow 2).const_mul 4).mul (edge_P T y s)
  refine ((hu.add hv).add hw).congr_deriv ?_
  simp only [C,p₂,Tilt.p,Pi.pow_apply]
  ring

section

variable {u w : ℝ → ℝ} {t du dw : ℝ}
    (hu : HasDerivAt u du t) (hw : HasDerivAt w dw t)

include hu hw

lemma along_P : HasDerivAt (fun z => T.P |u z| (w z))
    ((T.v (w t)*D T (u t) (w t) - u t*T.p |u t| (w t))*du + T.p |u t| (w t)*dw) t :=
  along (f:=fun y => T.P |y|) (d:=fun y => T.p |y|) hu hw
    (tilt_P T _ _) (edge_P T) (p_joint T)

lemma along_G : HasDerivAt (fun z => T.G |u z| (w z))
    ((R T (u t) (w t) - 2*u t*T.P |u t| (w t))*du + T.P |u t| (w t)*dw) t :=
  along (f:=fun y => T.G |y|) (d:=fun y => T.P |y|) hu hw
    (tilt_G T _ _) (edge_G T) (P_joint T)

lemma along_R : HasDerivAt (fun z => R T (u z) (w z))
    (((w t-(u t)^2+2*T.q (w t)^2)*T.p |u t| (w t) -
      4*T.q (w t)*T.v (w t)*T.P |u t| (w t))*du +
      (T.v (w t)*D T (u t) (w t)+u t*T.p |u t| (w t))*dw) t := by
  refine along (f:=R T) (d:=fun y s => T.v s*D T y s+y*T.p |y| s) hu hw
    (tilt_R T _ _) (edge_R T) ?_
  have hv : Continuous T.v := continuous_iff_continuousAt.mpr
    (fun s => (T.scalar.second s).continuousAt)
  exact ((hv.comp continuous_snd).mul (D_joint T)).add (continuous_fst.mul (p_joint T))

end

end Kpz.Profile.Painleve.Evolution
