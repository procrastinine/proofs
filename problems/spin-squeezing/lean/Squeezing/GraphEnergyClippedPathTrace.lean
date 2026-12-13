module

public import Squeezing.GraphEnergyClippedPathModes
public import Squeezing.GraphEnergyClippedPathBessel

@[expose] public section

/-!
# Bounding the inverse trace on an interval

For each edge the squared row norm of the least-norm inverse of incidence
is bounded by the squared norm of a prefix indicator.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture
open scoped ComplexConjugate InnerProductSpace

namespace Path
variable {N r : ℕ} {v : Space N} {i j : Fin N} {y z : ℝ}


namespace Spectrum
variable (s : Spectrum r)

theorem row_trace (e : Fin r) : ∑ k, s.b k e ^ 2 / s.rate k ≤ (r:ℝ)+1 := by
  have hh := bessel s.orthogonal s.pos (step e)
  have hp (k : Fin r) : project s.a (step e) k = s.b k e := s.prefix_sum k e
  simp only [hp,Real.norm_eq_abs,sq_abs] at hh
  refine hh.trans ?_
  calc
    _ ≤ ∑ _i : Fin (r+1), (1:ℝ) := by
      apply sum_le_sum
      intro i _
      unfold step
      split <;> norm_num
    _ = _ := by simp

theorem trace_bound : ∑ k, (s.rate k)⁻¹ ≤ (r:ℝ)*(r+1) := by
  calc
    _ = ∑ k, ∑ e, s.b k e ^ 2 / s.rate k := by
      apply sum_congr rfl
      intro k _
      rw [←sum_div]
      simp only [sq,s.basis,ite_true,one_div]
    _ ≤ (r:ℝ)*(r+1) := by
      rw [sum_comm]
      simpa [mul_add] using sum_le_sum (s := univ) fun e _ => s.row_trace e

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem expansion (w : Fin (r+1) → H) (k : Fin r) :
    project s.a w k = ∑ e, s.b k e • (w e.castSucc - w e.succ) := by
  simp only [project,s.lift,sum_smul,mul_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [←smul_sum]
  simp [gradient,sub_smul,sum_sub_distrib]

theorem combine (w : Fin r → H) :
    ∑ e, ‖∑ k, s.b k e • w k‖^2 = ∑ k, ‖w k‖^2 := by
  simpa only [one_mul] using synthesis (d := fun _ => 1) s.basis w

end Spectrum

end Path

end Squeezing.GraphEnergy.Clipped
