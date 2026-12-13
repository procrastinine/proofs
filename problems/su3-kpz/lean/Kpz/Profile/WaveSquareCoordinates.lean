module

public import Kpz.Profile.WaveSquareDiskDirection

/-!
# Local spectral coordinates

Reciprocal translation moves the pole to the origin of either edge,
preserving the adjoint symmetry of the logarithmic phase.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate

namespace Square.Disk

lemma Fits.conjugate {R v r : ℝ} {z : ℂ} (h : Fits R v r) (hz : ‖z‖ ≤ R) :
    conj (angle v r (conj z)) = -angle v r z := by
  have hc : conj ((r:ℂ) * vector v (conj z)) = -((r:ℂ) * vector v z) := by
    simp [vector,map_ofNat,neg_div]
  have hu := h.local_norm (show ‖conj z‖ ≤ R by simpa using hz)
  have hp (y : ℂ) (hy : ‖y‖ ≤ 1/2) : conj (Complex.log (1 + y)) =
      Complex.log (conj (1 + y)) := by
    apply (Complex.log_conj _ _).symm
    apply Complex.slitPlane_arg_ne_pi
    rw [Complex.mem_slitPlane_iff]
    left
    rw [Complex.add_re,Complex.one_re]
    linarith only [(abs_le.mp ((Complex.abs_re_le_norm _).trans hy)).1]
  rw [angle,ratio,map_sub,hp _ hu,hp _ (show ‖-((r:ℂ)*vector v (conj z))‖ ≤ 1/2 by
    rwa [norm_neg]),map_add,map_one,map_add,map_one,map_neg,hc,neg_neg,angle,ratio,neg_sub]

def localize (b : ℝ) (w : ℂ) := w/(1+b*w)

lemma localize_norm {w : ℂ} (hw : ‖w‖ ≤ 1/4) {b : ℝ} (hb : |b| ≤ 1) :
    ‖localize b w‖ ≤ 1/2 := by
  have hv : ‖(b:ℂ)*w‖ ≤ 1/4 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans hw
  have hs := norm_sub_le (1+(b:ℂ)*w) ((b:ℂ)*w)
  rw [add_sub_cancel_right,norm_one] at hs
  rw [localize,norm_div,div_le_iff₀ (by linarith)]
  linarith

lemma localize_angle {w : ℂ} {b : ℝ} (h : 1+(b:ℂ)*w ≠ 0) (v r : ℝ) :
    angle (v-b) r (localize b w) = angle (v-0) r w := by
  have he : vector (v-b) (localize b w) = vector (v-0) w := by
    rw [vector,vector,localize,Complex.ofReal_sub,sub_zero,mul_div_assoc',mul_div_assoc',
      add_div' _ _ _ h,div_div_div_cancel_right₀ h]
    ring_nf
  rw [angle,he,angle]

end Square.Disk

end Kpz.Profile.UniformColour.Certificate
