import Kpz.WeakField.Signal
import Kpz.WeakField.Variation

/-!
# Uniform convergence of the slope near zero field

The slope of the current overlap is a third cumulant. The remainder
for changing the field grows at most as the fourth power of the
number of cells. Thus geometric convergence holds uniformly in a
fixed field interval for the slope as well.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows
open Kpz.ThermalState Kpz.ThermalHierarchy Kpz.Yangian.Periodic Kpz.Setting
open Kpz.Yangian hiding centered
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.WeakField

variable {d m n : ℕ} [NeZero d] [NeZero m] [NeZero n] {K : ℝ}

namespace Experiment

variable (E : Experiment d) {s t : ℝ}

lemma slope (hn : 4 ≤ n) (m : ℕ) (s : ℝ) :
    HasDerivAt (E.overlap m n)
      (-(third (tilt (hamiltonian hn E.h) E.β (hamiltonian hn E.q) s) 1
        (hamiltonian hn E.q) (hamiltonian hn E.x) (hamiltonian hn E.j)).re / (m*n:ℕ)) s := by
  rw [E.overlap_eq hn]
  exact signal_derivative (hamiltonian_star hn E.energy) (hamiltonian_star hn E.spin)
    (E.conserved hn) _ _ _ _ _

lemma remainder (hm : E.Bounded K) (_hK : 0 ≤ K) (m : ℕ) [NeZero m]
    (hn : 4 ≤ n) (s : ℝ) (ht : 0 < t) :
    |E.overlap m n (s+t) - E.overlap m n s - t * deriv (E.overlap m n) s| ≤
      28 * K^4 * (n:ℝ)^4 * t^2 := by
  rw [E.overlap_eq hn]
  refine (signal_remainder E.β (hamiltonian_star hn E.energy) (hamiltonian_star hn E.spin)
    (E.conserved hn) _ _ (size_one m n) s ht).trans ?_
  calc
    _ ≤ 28 * ((n:ℝ) * K)^2 * ((n:ℝ) * K) * ((n:ℝ) * K) * t^2 := by
      gcongr
      · exact (ring_norm hn _).trans (mul_le_mul_of_nonneg_left hm.spin (by positivity))
      · exact (ring_norm hn _).trans (mul_le_mul_of_nonneg_left hm.test (by positivity))
      · exact (ring_norm hn _).trans (mul_le_mul_of_nonneg_left hm.flux (by positivity))
    _ = _ := by ring

theorem geometric_slope (d m : ℕ) [NeZero d] [NeZero m] (hK : 0 ≤ K) :
    Geometric {w : Experiment d × ℝ | w.1.Bounded K ∧ |w.2| ≤ 1/2}
      (fun n w => deriv (w.1.overlap m n) w.2) := by
  refine (geometric_overlap d m hK).derivative (fun w t => (w.1,w.2+t)) ?_
    (K:=28*K^4) (by positivity) 4 ?_
  · intro w hw t ht
    exact ⟨hw.1,(abs_add_le _ _).trans (by rw [abs_of_nonneg ht.1]; linarith [hw.2,ht.2])⟩
  filter_upwards [eventually_ge_atTop 4] with n hn
  let _ : NeZero n := ⟨by omega⟩
  intro w hw t ht
  simp only [add_zero]
  exact w.1.remainder hw.1 hK m hn w.2 ht

end Experiment

end Kpz.WeakField
