module

public import Kpz.Profile.WaveSquareContour
public import Kpz.Profile.WaveSquareObservation
public import Kpz.Profile.WaveSquareDrift

/-!
# Spectral points of the two boundary derivatives

The second boundary uses the reciprocal spectral parameter. On the
smaller annulus both orientations fit in each contour, and the cost
of the coefficient prefactor is uniform.
-/

@[expose] public section

noncomputable section

open Real

namespace Kpz.Profile.UniformColour.Certificate.Square.Variation

def boundary (i : Fin 2) (z : ℂ) : ℂ := if i = 0 then spectral 1 z else (spectral 1 z)⁻¹

variable {z : ℂ} {L R : ℝ}

private lemma modulus (i : Fin 2) (hz : |z.im| ≤ thickness L) :
    ‖boundary i z‖ ≤ exp (thickness L) := by
  have he : ‖spectral 1 z‖ = exp (-z.im) := by
    rw [spectral,norm_neg,Complex.norm_exp]
    simp
  unfold boundary
  split
  · rw [he]
    exact Real.exp_le_exp.mpr ((neg_le_abs _).trans hz)
  rw [norm_inv,he,← Real.exp_neg,neg_neg]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans hz)

lemma boundary_bounds (hL : 10^27 ≤ L) (hz : |z.im| ≤ thickness L) (i : Fin 2)
    (hR : exp (1/(100*L)) ≤ R) :
    ‖1 + boundary i z‖ ≤ 3 ∧ ‖boundary i z‖/R ≤ exp (-(1/(110*L))) := by
  have hl : 1 < L := lt_of_lt_of_le (by norm_num) hL
  have hl' := zero_lt_one.trans hl
  have hg : 1 ≤ log L := by
    have he := Real.log_le_log (by positivity) hL
    rw [Real.log_pow] at he
    norm_num at he
    linarith only [he,log_ten_lower]
  have hg' := Real.log_pos hl
  have hs : thickness L ≤ 1/(10^4*L) := by
    rw [thickness,← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    exact le_mul_of_one_le_right (by positivity) hg
  constructor
  · apply (norm_add_le _ _).trans
    rw [norm_one]
    have hx : 1/(10^4*L) ≤ log 2 := by
      calc
        _ ≤ 1/10^4 := one_div_le_one_div_of_le (by positivity)
          (le_mul_of_one_le_right (by positivity) hl.le)
        _ ≤ _ := by linarith only [Real.log_two_gt_d9]
    have he := (modulus i hz).trans
      ((Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)).mp (hs.trans hx))
    linarith only [he]
  apply le_trans (div_le_div₀ (by positivity) (modulus i hz) (by positivity) hR)
  rw [← Real.exp_sub,Real.exp_le_exp]
  apply le_trans (sub_le_sub hs (le_refl (1/(100*L))))
  field_simp
  norm_num

end Kpz.Profile.UniformColour.Certificate.Square.Variation
