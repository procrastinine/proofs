module

public import Squeezing.SpectrumWeak
public import Squeezing.MixedNoiseAverage

@[expose] public section

/-!
# Finite spin costs associated with an equilibrium spectrum
-/

noncomputable section
namespace Squeezing.RotationSpectrum
open Filter
open scoped Topology


open ChainOperators Conjecture Mixed MixedNoise

/-- A centered transverse plane and a multiplier s on its Y component.
For the spectrum theorem s = χ/(m t), so the entries a,b,c below refer
to Z and sY. The physical readout uses the unscaled spins. -/
structure Readout where
  N : ℕ
  pos : 0 < N
  state : Op N
  density : 0 ≤ state
  normalized : basisTrace state = 1
  y : mean state (jy N) = 0
  z : mean state (jz N) = 0
  s : ℝ
  scale : 0 < s

namespace Readout

variable (w : Readout)

def p := magnetization w.state
def a := secondZ w.state
def b := w.s*cross w.state
def c := w.s^2*secondY w.state

def determinant := w.a*w.c-w.b^2
def trial := w.c*w.determinant / ((w.c^2+(w.s*w.b)^2)*w.p^2)
def bound := w.determinant / ((w.c+w.s^2*w.a)*w.p^2)

theorem variances : 0 ≤ w.a ∧ 0 ≤ w.c := by
  obtain ⟨_,_,_,hy,_⟩ := density_bounds w.pos w.density w.normalized
  have hB : (jz w.N).toLinearMap.IsSymmetric := by
    rw [←PathQuench.transverse_z]
    exact transverse_symmetric _ _
  have hz := mean_variance w.density w.normalized hB
  exact ⟨mul_nonneg (by positivity) ((sq_nonneg _).trans hz),
    mul_nonneg (sq_nonneg _) hy⟩

theorem witness (q : ℝ) :
    Witness w.state q ↔ w.p ≠ 0 ∧ ∃ u v : ℝ, u^2+v^2=1 ∧
      w.c*u^2 + 2*w.b*u*(w.s*v) + w.a*(w.s*v)^2 ≤ q*w.p^2*w.s^2 := by
  rw [witness_plane_general w.pos w.y w.z]
  apply and_congr_right
  intro _
  refine exists_congr fun u => exists_congr fun v => and_congr_right fun _ => ?_
  have hp := w.scale
  rw [←mul_le_mul_iff_left₀ (pow_pos hp 2)]
  unfold a b c p
  ring_nf

theorem estimate {q : ℝ} (hw : Witness w.state q) :
    w.determinant ≤ (w.c+w.s^2*w.a)*q*w.p^2 := by
  obtain ⟨_,u,v,hunit,hcost⟩ := (w.witness _).mp hw
  obtain ⟨ha,hc⟩ := w.variances
  have hs := w.scale
  have h := mul_le_mul_of_nonneg_left hcost
    (show 0 ≤ w.c+w.s^2*w.a by positivity)
  apply (mul_le_mul_iff_right₀ (pow_pos hs 2)).mp
  unfold determinant
  linear_combination h + sq_nonneg (w.c*u+w.b*w.s*v) +
    sq_nonneg (w.s*w.b*u+w.s^2*w.a*v) - w.s^2*(w.a*w.c-w.b^2)*hunit

theorem lower (hc : 0 < w.c) {q : ℝ} (hw : Witness w.state q) : w.bound ≤ q := by
  have hp := ((w.witness _).mp hw).1
  have ha := w.variances.1
  rw [bound,div_le_iff₀ (by positivity)]
  linear_combination w.estimate hw

theorem upper (hp : w.p ≠ 0) (hc : 0 < w.c) : Witness w.state w.trial := by
  let R := Real.sqrt (w.c^2+(w.s*w.b)^2)
  have hr : 0 < R := by unfold R; positivity
  have he : R^2 = w.c^2+(w.s*w.b)^2 := Real.sq_sqrt (by positivity)
  rw [w.witness]
  refine ⟨hp,w.s*w.b/R,-w.c/R,?_,le_of_eq ?_⟩
  · rw [div_pow,div_pow,neg_sq,←add_div,add_comm,←he,div_self (by positivity)]
  rw [trial,←he,determinant]
  field_simp
  ring

end Readout

end Squeezing.RotationSpectrum
