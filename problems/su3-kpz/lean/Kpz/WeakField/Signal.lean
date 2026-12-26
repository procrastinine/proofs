import Kpz.WeakField.UniformMean

/-!
# The current overlap as a derivative of a local mean

Differentiating in the conserved test gives the connected overlap.
The approximation by a finite difference costs only a cubic power
of the number of cells, so this overlap too converges geometrically.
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

def overlap (m n : ℕ) : ℝ → ℝ :=
  if hn : 4 ≤ n then
    let _ : NeZero n := ⟨by omega⟩
    signal (hamiltonian hn E.h) (hamiltonian hn E.q) (hamiltonian hn E.x)
      (hamiltonian hn E.j) E.β (m*n:ℕ)
  else 0

lemma overlap_eq (hn : 4 ≤ n) (m : ℕ) :
    E.overlap m n = signal (hamiltonian hn E.h) (hamiltonian hn E.q)
      (hamiltonian hn E.x) (hamiltonian hn E.j) E.β (m*n:ℕ) := by
  rw [overlap,dite_eq_left hn]

lemma size_one (m n : ℕ) [NeZero m] [NeZero n] : 1 ≤ |((m*n:ℕ):ℝ)| := by
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast Nat.mul_pos (NeZero.pos m) (NeZero.pos n)

lemma mean_remainder (hm : E.Bounded K) (_hK : 0 ≤ K) (m : ℕ) [NeZero m]
    (hn : 4 ≤ n) (s : ℝ) (ht : 0 < t) :
    |means m n (E,s,t) - means m n (E,s,0) - t * E.overlap m n s| ≤
      6 * K^2 * K * (n:ℝ)^3 * t^2 := by
  have he := tilt_remainder 1
    (tilt_herm (hamiltonian_star hn E.energy) (hamiltonian_star hn E.spin) E.β s)
    (hamiltonian_star hn E.test) (E.commute hn s) (hamiltonian hn E.j)
    (L := -((m*n:ℕ):ℝ)) (by rw [abs_neg]; exact size_one m n) 0 ht
  rw [zero_add,connected,tilt_gibbs,tilt_gibbs,tilt_gibbs,neg_div_neg_eq] at he
  simp only [means,fieldMean_eq E.j E.β hn,E.overlap_eq hn,signal,connected,tilt_gibbs]
  refine he.trans ?_
  calc
    _ ≤ 6 * ((n:ℝ) * K)^2 * ((n:ℝ) * K) * t^2 := by
      gcongr
      · exact (ring_norm hn _).trans (mul_le_mul_of_nonneg_left hm.test (by positivity))
      · exact (ring_norm hn _).trans (mul_le_mul_of_nonneg_left hm.flux (by positivity))
    _ = _ := by ring

theorem geometric_overlap (d m : ℕ) [NeZero d] [NeZero m] (hK : 0 ≤ K) :
    Geometric {w : Experiment d × ℝ | w.1.Bounded K ∧ |w.2| ≤ 1}
      (fun n w => w.1.overlap m n w.2) := by
  refine (geometric d m hK).derivative (fun w t => (w.1,w.2,t)) ?_
    (K:=6*K^2*K) (by positivity) 3 ?_
  · intro w hw t ht
    exact ⟨hw.1,hw.2,by rw [abs_of_nonneg ht.1]; linarith [ht.2]⟩
  filter_upwards [eventually_ge_atTop 4] with n hn
  let _ : NeZero n := ⟨by omega⟩
  exact fun w hw t ht => w.1.mean_remainder hw.1 hK m hn w.2 ht

end Experiment

end Kpz.WeakField
