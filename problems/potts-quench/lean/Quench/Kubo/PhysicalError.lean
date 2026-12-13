module

public import Quench.Kubo.MovingMark
public import Quench.Kubo.SpatialField
public import Quench.Kubo.TiltSum

/-!
# From static partition estimates to nonlinear spin readings

The strengths of the source and detector are both adjustable. The
same estimate applies for all physical times because conjugating by
the unperturbed dynamics does not change the partition function.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n : ℕ} {p β t τ : ℝ} {f : C → ℝ}

local notation "X" => (Fin n → C)


open scoped Matrix.Norms.Operator

open NormedSpace

variable {A R : ℝ}

variable [NeZero n] {s a M z : ℝ} {g : Fin n → C → ℝ}

theorem spatial_tilted (h : BoundedTilt (M * trace (heatMatrix C n β)) (exponent C n β)
      (embed X (β • (s • spinField g))) R)
    (hd : BoundedTilt (M * trace (heatMatrix C n β)) (exponent C n β)
      (a • embed X (Twist.site 0 f)) R)
    (hR : 0 < R) (hm : 0 < M) (t : ℝ) :
    DiscBound (tiltedReading (exponent C n β) (embed X (β • (s • spinField g)))
      (moved t (a • embed X (Twist.site 0 f)))) (tiltRadius R M) (4*M/R) :=
  h.reading (hd.evolve t) (norm_partition C n β) hR hm (partition_pos C n β)

theorem spatial_error (hf : ∑ i, f i = 0)
    (h : BoundedTilt (M * trace (heatMatrix C n β)) (exponent C n β)
      (embed X (β • (s • spinField g))) R)
    (hd : BoundedTilt (M * trace (heatMatrix C n β)) (exponent C n β)
      (a • embed X (Twist.site 0 f)) R)
    (hR : 0 < R) (hm : 0 < M) (t : ℝ) (hz : |z| < tiltRadius R M) (hne : z ≠ 0) :
    |a * spatial β t f n g (s*z) / z - a*s * deriv (spatial β t f n g) 0| ≤
      (16*M/R/tiltRadius R M^2) * |z| := by
  have he := h.error (hd.evolve t) (norm_partition C n β) hR hm (partition_pos C n β)
    (f := fun y => a * spatial β t f n g (s*y)) (physical_reading _ _ _ _ _ _) hz hne
  have h₁ := spatial_deriv β t f g
  have h₂ : HasDerivAt (fun y : ℝ => a * spatial β t f n g (s*y))
      (a*s * deriv (spatial β t f n g) 0) 0 := by
    have hh : HasDerivAt (spatial β t f n g) (deriv (spatial β t f n g) 0) (s*0) := by
      rw [mul_zero,h₁.deriv]
      exact h₁
    have hc := (hh.comp 0 ((hasDerivAt_id' (0:ℝ)).const_mul s)).const_mul a
    rw [mul_one,mul_comm (deriv _ _),← mul_assoc] at hc
    exact hc
  rw [mul_zero,spatial_zero hf,mul_zero,sub_zero,h₂.deriv] at he
  exact he

end Quench.Potts.Kubo
end
