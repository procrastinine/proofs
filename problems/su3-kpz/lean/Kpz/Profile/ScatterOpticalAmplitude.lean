import Kpz.Profile.SharpPhysical
import Kpz.Profile.ScatterOpticalPositive
import Kpz.Profile.ScatterOpticalNormalizer

/-!
# Explicit amplitude bounds for the exchange chain

A single family of row estimates gives lower bounds both for the
curvature of the charge wave and for the amplitude of the current
density. The latter uses the smooth test of the limiting measure.
-/

noncomputable section
open Matrix Real MeasureTheory Set Filter Topology

namespace Kpz.Profile
open Kpz.Fibre Kpz.Rows Kpz.Setting Kpz.Transport Kpz.ZeroMomentum

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {G : ℝ → ℝ}

theorem StrongLimit.optical_lower (h : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) {r A : ℝ}
    (hr : 0 < r) (ha : 0 < A) :
    let m := (d:ℝ)+1
    let V := r^2+1/4
    (2*r*A/V-(V-1/(2*m))*A^4)/(m*Optical.smoothNormalizer) ≤ Optical.coefficient G := by
  intro m V
  rw [Optical.coefficient,Optical.smoothNormalizer_eq,
    show m*(2*momentNormalizer (4/3)*Optical.normalizer) =
      m*Optical.normalizer*(2*momentNormalizer (4/3)) by ring,←div_div]
  exact div_le_div_of_nonneg_right (h.zero_optimized hd hH h0 ht hr ha)
    (mul_nonneg (by norm_num) (momentNormalizer_pos (by norm_num) (by norm_num)).le)

/-- The bounds use the same unique profile as the current laws.
The two parameters are independent and may be varied with the dimension. -/
theorem exchange_positive (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) :
    ∃ G : ℝ → ℝ, StrongLimit q G ∧
      (∀ r A : ℝ, 0 < r → 0 < A →
        let m := (d:ℝ)+1
        let V := r^2+1/4
        (2*r*A/V-(V-1/(2*m))*A^4)/(m*Optical.normalizer) ≤ G 0 ∧
        (2*r*A/V-(V-1/(2*m))*A^4)/(m*Optical.smoothNormalizer) ≤ Optical.coefficient G) ∧
      (4*√2/3-3/8)/(((d:ℝ)+1)*Optical.normalizer) ≤ G 0 ∧
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ v : ℝ, 0 < v →
        |v^(1/3:ℝ)*smoothCurrent (Ik q 0) v - Optical.normalizer*G 0| ≤ C*v^c) := by
  obtain ⟨G,h,_⟩ := exchange_limit hd hH h0 ht
  exact ⟨G,h,fun _ _ hr ha => ⟨h.zero_optimized hd hH h0 ht hr ha,
    h.optical_lower hd hH h0 ht hr ha⟩,h.zero_explicit hd hH h0 ht,h.smooth_rate hd hH h0 ht⟩

end Kpz.Profile
