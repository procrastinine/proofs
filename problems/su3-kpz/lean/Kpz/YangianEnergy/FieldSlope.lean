import Kpz.YangianEnergy.FieldMean
import Kpz.YangianEnergy.TiltRemainder

/-!
# Uniform estimates for the two field derivatives

At zero spin field the spin has mean zero. The first derivative of
the negative current mean is therefore exactly the spin-current
correlation per site. Its derivative in the other field is the static
quantity used for the lower bound.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Yangian Kpz.ThermalState
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.Yangian.Periodic

open Kpz.ThermalHierarchy

variable {d m n : ℕ} [NeZero d] [NeZero m] [NeZero n] {h W Y : Two d}
    (hh : hᴴ = h) (hw : Wᴴ = W) (hy : Yᴴ = Y) (J : Two d) (β : ℝ) (hn : 4 ≤ n)

def fieldDrift (m : ℕ) (h W Y J : Two d) (β : ℝ) {n : ℕ} [NeZero n] (hn : 4 ≤ n) (s : ℝ) :=
  (gibbs (tilt (hamiltonian hn h) β (hamiltonian hn W) s)
    1 (hamiltonian hn Y * hamiltonian hn J)).re / (m*n : ℕ)

private lemma size_one (m n : ℕ) [NeZero m] [NeZero n] : 1 ≤ |((m*n:ℕ):ℝ)| := by
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast Nat.mul_pos (NeZero.pos m) (NeZero.pos n)

include hh hw

include hy in
lemma fieldMean_remainder (m : ℕ) [NeZero m] (s : ℝ)
    (hs : Commute (tilt (hamiltonian hn h) β (hamiltonian hn W) s) (hamiltonian hn Y))
    (hz : gibbs (tilt (hamiltonian hn h) β (hamiltonian hn W) s) 1 (hamiltonian hn Y) = 0)
    {t : ℝ} (ht : 0 < t) :
    |fieldMean m h W Y J β n (s,t) - fieldMean m h W Y J β n (s,0) -
      t * fieldDrift m h W Y J β hn s| ≤
      (6 * ‖Y‖^2 * ‖J‖) * (n:ℝ)^3 * t^2 := by
  have he := tilt_remainder 1
    (tilt_herm (hamiltonian_star hn hh) (hamiltonian_star hn hw) β s)
    (hamiltonian_star hn hy) hs (hamiltonian hn J)
    (L := -((m*n:ℕ):ℝ)) (by rw [abs_neg]; exact size_one m n) 0 ht
  rw [zero_add, connected, tilt_gibbs, tilt_gibbs, tilt_gibbs, hz, zero_mul, sub_zero, neg_div_neg_eq] at he
  rw [fieldMean_eq J β hn, fieldMean_eq J β hn, fieldDrift, tilt_gibbs]
  refine he.trans ?_
  calc
    _ ≤ 6 * ((n:ℝ) * ‖Y‖)^2 * ((n:ℝ) * ‖J‖) * t^2 := by gcongr <;> apply ring_norm
    _ = _ := by ring

variable (hc : Commute (hamiltonian hn h) (hamiltonian hn W))
include hc

lemma fieldDrift_hasDerivAt (m : ℕ) (Y : Two d) (s : ℝ) :
    HasDerivAt (fieldDrift m h W Y J β hn)
      (-(connected (tilt (hamiltonian hn h) β (hamiltonian hn W) s)
        1 (hamiltonian hn W) (hamiltonian hn Y * hamiltonian hn J)).re / (m*n : ℕ)) s :=
  (tilt_real_deriv β (hamiltonian_star hn hh) (hamiltonian_star hn hw) hc _ s).div_const _

lemma fieldDrift_remainder (m : ℕ) [NeZero m] (Y : Two d) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    |fieldDrift m h W Y J β hn (s+t) - fieldDrift m h W Y J β hn s -
      t * deriv (fieldDrift m h W Y J β hn) s| ≤
      (6 * ‖W‖^2 * (‖Y‖ * ‖J‖)) * (n:ℝ)^4 * t^2 := by
  rw [(fieldDrift_hasDerivAt hh hw J β hn hc m Y s).deriv]
  refine (tilt_remainder β (hamiltonian_star hn hh) (hamiltonian_star hn hw)
    hc (hamiltonian hn Y * hamiltonian hn J) (size_one m n) s ht).trans ?_
  have hY := (norm_mul_le _ _).trans (mul_le_mul (ring_norm hn Y) (ring_norm hn J)
    (norm_nonneg _) (by positivity))
  calc
    _ ≤ 6 * ((n:ℝ) * ‖W‖)^2 * (((n:ℝ)*‖Y‖)*((n:ℝ)*‖J‖)) * t^2 := by
      gcongr
      · apply ring_norm
    _ = _ := by ring

end Kpz.Yangian.Periodic
